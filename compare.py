"""Compare verified results from identical completed targets in the active release."""
import argparse
from deploy import destination, remote

if __name__=="__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    remote(f"cd {destination()}/project && python3 remote/report.py compare",check=True)
