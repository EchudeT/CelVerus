"""Historical statement-line matching followed by lexical-token LCS on the remainder."""
from collections import Counter
import re

LEX=re.compile(r"\w+|=~~=|=~=|!~=|<==>|==>|<==|::|->|=>|==|!=|<=|>=|&&|\|\||<<|>>|\.\.=|\.\.|[^\s]")


def lines(body):
    from path_induction import rep
    raw=body.strip()[1:-1]
    prefix=b"proof fn f(){"
    tree=rep.syntax().parse(prefix+raw+b"}")
    buf=bytearray(raw)
    for n in rep.walk(tree.root_node):
        if n.type in ("line_comment","block_comment"):
            start,end=n.start_byte-len(prefix),n.end_byte-len(prefix)
            buf[start:end]=re.sub(rb"[^\r\n]",b" ",buf[start:end])
    return [tuple(LEX.findall(line)) for line in buf.decode().splitlines() if line.strip()]


def counts(seed,proof):
    initial,final=lines(seed),lines(proof)
    common=Counter(initial)&Counter(final)
    def leftover(rows):
        quota=common.copy()
        for row in rows:
            if quota[row]:
                quota[row]-=1
            else:
                yield from row
    positions={}
    for i,t in enumerate(leftover(final)):
        positions[t]=positions.get(t,0)|(1<<i)
    state=0
    for t in leftover(initial):
        union=state|positions.get(t,0)
        state=union&~(union-((state<<1)|1))
    return dict(retained_tokens=sum(len(row)*n for row,n in common.items())+state.bit_count(),
                proof_tokens=sum(map(len,final)))
