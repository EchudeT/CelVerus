"""Serve the official Nomic ONNX weights through Ollama's embeddings protocol."""
import argparse
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import os
from pathlib import Path
import time

import numpy as np
import onnxruntime as ort
from tokenizers import Tokenizer


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--model-dir', type=Path, required=True)
    parser.add_argument('--port', type=int, default=11535)
    args = parser.parse_args()
    options = ort.SessionOptions()
    options.intra_op_num_threads = 2
    model = args.model_dir/'onnx/model.onnx'
    if cache := os.environ.get("KVERUS_MAPPED_NOMIC"):
        from onnx_storage import mapped_model
        model = mapped_model(model,Path(cache))
        options.enable_cpu_mem_arena = False
        options.add_session_config_entry("session.disable_prepacking", "1")
    session = ort.InferenceSession(str(model), options,
                                  providers=['CPUExecutionProvider'])
    tokenizer = Tokenizer.from_file(str(args.model_dir / 'tokenizer.json'))
    tokenizer.enable_truncation(max_length=8192)

    class Handler(BaseHTTPRequestHandler):
        def do_GET(self):
            self.send_response(200)
            self.end_headers()
            self.wfile.write(b'{"model":"nomic-embed-text-v1.5","backend":"onnx-fp32"}')

        def do_POST(self):
            start = time.perf_counter()
            try:
                body = json.loads(self.rfile.read(int(self.headers['Content-Length'])))
                if self.path != '/api/embeddings':
                    raise ValueError('Only /api/embeddings is supported')
                encoded = tokenizer.encode(body['prompt'])
                ids = np.asarray([encoded.ids], dtype=np.int64)
                mask = np.asarray([encoded.attention_mask], dtype=np.int64)
                feeds = {'input_ids': ids, 'attention_mask': mask,
                         'token_type_ids': np.asarray([encoded.type_ids], dtype=np.int64)}
                hidden = session.run(None, feeds)[0]
                pooled = (hidden * mask[..., None]).sum(axis=1) / mask.sum(axis=1, keepdims=True)
                # Model card: mean pooling, layer normalization, then L2 normalization.
                pooled = (pooled-pooled.mean(axis=1,keepdims=True)) / np.sqrt(pooled.var(axis=1,keepdims=True)+1e-5)
                pooled = pooled / np.maximum(np.linalg.norm(pooled, axis=1, keepdims=True), 1e-12)
                payload = json.dumps({'embedding': pooled[0].tolist()}).encode()
                self.send_response(200)
                self.send_header('Content-Type', 'application/json')
                self.send_header('Content-Length', str(len(payload)))
                self.end_headers()
                self.wfile.write(payload)
                print(json.dumps({'tokens': len(encoded.ids), 'seconds': time.perf_counter()-start}), flush=True)
            except Exception as exc:
                self.send_error(500, str(exc))

        def log_message(self, *_):
            pass

    print('Nomic FP32 embedding service ready', flush=True)
    ThreadingHTTPServer(('127.0.0.1', args.port), Handler).serve_forever()


if __name__ == '__main__':
    main()
