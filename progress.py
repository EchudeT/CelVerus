"""Show live queue progress from the Windows workstation."""
import argparse
import time
from deploy import destination, remote

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--watch",action="store_true",help="refresh every 30 seconds")
    parser.add_argument("--errors",action="store_true",help="list exceptional task IDs and log files")
    args=parser.parse_args()
    action="failures" if args.errors else "progress"
    dest=destination()
    try:
        while True:
            remote(f"cd {dest}/project && python3 remote/report.py {action}",check=True)
            if not args.watch:
                break
            time.sleep(30)
    except KeyboardInterrupt:
        pass
