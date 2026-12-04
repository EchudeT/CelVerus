# CelVerus

CelVerus searches visible Verus contracts for proof steps, proposes proof bodies in the remaining local context, and verifies the selected candidate in the original crate.

## Linux repository experiment

The queue runs CelVerus, the official KVerus function-level prover (eb08a42f), and Microsoft's VeruSAGE agent (828bf018). The target lists contain the 104 MathSpec proof functions and the 114 active CortenMM proof functions in the existing development panel. Each target retains its original signature and surrounding code. Each method gets one attempt, 1,800 seconds including replay, and USD 0.10 with gpt-6.1-terra/low. Input, cached input, and output are priced at USD 1.00, 0.05, and 5.00 per million tokens. The batch records missing usage separately and retains the corresponding fee reservation.

CelVerus uses the native repository contract search, interval induction generator and local edit dialogue in submit mode. KVerus indexes the masked crate with PromeX and uses the existing Nomic embedding model and vstd index. VeruSAGE receives the masked target module, with each proof candidate projected into the original crate for verifier feedback. The common evaluator transplants only the generated target body into a pristine checkout. Each task has its own receipt, proof and replay summary.

On the Windows research workstation, run the following in the PowerShell session with the working SSH identity and GitHub credentials.

```powershell
python "D:\科研工作区\CelVerus\deploy.py"
```

The launcher tries a normal push to the configured GitHub origin. It uses a Git bundle for the same commit when the server cannot clone from GitHub or the local push fails. Both cases use the same separate transfer of the Nomic weights and vstd index. Only the current provider URL and API token travel through SSH stdin to the detached runner. The SSH key stays on the workstation. The launcher prints the absolute log path. All remote data live under the specified CodeVerify directory. The setup requires Linux x86-64 with git, Python 3, a C/C++ build toolchain, curl and unzip, and network access to the pinned sources, dependency registries and API provider.

[Target panels](panels) · [Batch entry point](remote/batch.py) · [Proof generation and replay](remote/worker.py) · [Source modules](03-studies/S012-shared-contract-cuts/02-src)
