"""Resume pending and exceptional targets in the deployed release."""
import argparse
from deploy import api, destination, start

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--failed-only",action="store_true",help="retry only exceptional/interrupted method-targets")
    args=parser.parse_args()
    start(destination(),"failed" if args.failed_only else "resume",api())
