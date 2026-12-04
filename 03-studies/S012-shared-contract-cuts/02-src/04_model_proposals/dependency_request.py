"""Choose a def-use path or contract before requesting a bounded, position-aware proof."""
from dataclasses import dataclass
import json
from types import SimpleNamespace

import connected_proof_sites as local
import loop_obligations as loops
import loop_relation_card as cards
import proof_dependencies as dep

a = local.a


def compact(node):
    return " ".join(a.txt(node).split())


def seed_task(search, verdict):
    sites=local.pick_sites(search,verdict["issues"])
    if not sites and search.target.mode=="proof":
        body=a.arg(search.target.node,"body")
        if body is None:
            return None
        points=local.issue_points(search,verdict["issues"])
        children=[n for n in body.named_children if n.type not in a.SKIP]
        stmt=next((n for n in children if any(n.start_byte<=pos<n.end_byte for pos,_,_ in points)),
                  children[-1] if children else None)
        pos=stmt.start_byte if stmt is not None else body.end_byte-1
        scope=a.lexical_env(body,pos,a.bound_params(search.target.params))
        goals=tuple(compact(n) for n in a.j.clauses(search.target,"ensures"))
        sites=[a.Site("proof",pos,pos,a.brief(stmt) if stmt is not None else "",scope,goals,0)]
    return local.Task(sites,None,"") if sites else None


@dataclass
class Option:
    kind: str
    name: str
    details: list
    nodes: list
    loop: object


class Menu:
    def __init__(self, search, verdict, initial):
        self.search = search
        self.initial = initial
        self.primary = initial.sites[0]
        self.index = dep.Definitions(search.target)
        self.use = self.index.at(self.primary.start)
        self.sites = a.sites(search)
        self.statements = {n.start_byte:n for n in a.walk(self.index.body)
                           if n.parent is not None and n.parent.type=="block"}
        self.loops = loops.loops(search.target)
        self.entry = [compact(n) for n in a.j.clauses(search.target,"requires")]
        self.posts = [compact(n) for n in a.j.clauses(search.target,"ensures")]
        self.verdict=verdict
        self.diagnostics = []
        for issue in verdict["issues"]:
            for sp in issue["spans"]:
                if not sp["is_primary"] or not sp["file_name"].replace("\\","/").endswith("candidate.rs"):
                    continue
                lo,hi=sp["byte_start"],sp["byte_end"]
                if self.index.body.start_byte<=lo<self.index.body.end_byte:
                    fragment=search.raw[lo:hi].decode() if hi-lo<=180 else ""
                    self.diagnostics.append((issue["message"]," ".join(fragment.split())))
                    break
        self.goal=next((g for g in a.local_goals(self.primary) if len(g)<=750),"")
        self.declarations=a.evidence(self.search,self.primary)
        self.options=self.options_for_use()

    def choose_loop(self,nodes):
        def rank(loop):
            offsets=[n.start_byte for n in nodes]+[self.use.start_byte]
            inside=sum(loop.start_byte<=p<loop.end_byte for p in offsets)
            return (inside,-min(min(abs(loop.start_byte-p),abs(loop.end_byte-p)) for p in offsets))
        return max(self.loops,key=rank) if self.loops else None

    def options_for_use(self):
        focus = a.logic.words(self.goal+" "+self.primary.syntax+" "+" ".join(v for _,v in self.diagnostics[:3]))
        scope = self.primary.scope
        var_options=[]
        for name in sorted(focus&scope.keys(),key=lambda n:(n not in a.logic.words(self.primary.syntax),n)):
            chain=self.index.slice(name,self.use)
            if chain:
                nodes=[d.node for d in chain]
                var_options.append(Option("definition",name,[
                    {"statement":dep.local_text(d.node),"under":dep.guards(d.node)} for d in chain],
                    nodes,self.choose_loop(nodes)))
        contracts=[]
        for path,decl,signature in self.declarations:
            block=a.arg(decl.node,"body")
            if decl.mode=="spec" and block is not None and (decl.module==self.search.target.module or
                    b"open" in decl.node.text[:block.start_byte-decl.node.start_byte].split()):
                children=[c for c in block.named_children if c.type not in a.SKIP]
                clauses=[compact(q) for n in children for q in cards.conjuncts(n)]
                relevant=sorted((q for q in clauses if len(q)<=650),key=lambda t:-len(focus&a.logic.words(t)))
            else:
                relevant=[]
                if decl.mode=="spec":
                    signature=signature.partition(" = ")[0]
            nodes=[n for n in self.statements.values() if decl.name in a.logic.words(self.statement(n))]
            contracts.append(Option("contract",path,[signature,*relevant[:1]],nodes,self.choose_loop(nodes)))
        result=[]
        # Keep each class visible even when the same state has many scalar aliases.
        for i in range(3):
            if i<len(var_options):
                result.append(var_options[i])
            if i<len(contracts):
                result.append(contracts[i])
        if self.posts or self.loops:
            nodes=[n for n in self.statements.values() if n.parent==self.index.body]
            result.append(Option("continuation","return and loop boundaries",self.posts[:2],nodes[-1:],self.choose_loop(nodes[-1:])))
        return result

    def program_edits(self,option,task):
        if option.kind!="contract":
            return
        chosen=[d for d in self.declarations if d[0]==option.name]
        for i,site in enumerate(task.sites):
            if site.kind not in {"proof","before","forall"}:
                continue
            if chosen[0][1].mode=="spec":
                values=["reveal("+option.name+");"]
            else:
                values=a.static(self.search,site,chosen)
            for value in values:
                if value:
                    yield i,local.focus.render(self.search,site,value)

    @staticmethod
    def statement(node):
        return dep.local_text(local.pre.unwrap_stmt(node))

    def selection_prompt(self):
        options={}
        for i,opt in enumerate(self.options):
            desc={"read":opt.kind,"of":opt.name}
            if opt.nodes:
                desc["touches"]=list(dict.fromkeys(self.region(n.start_byte,opt.loop) for n in opt.nodes))
            options[str(i)]=desc
        request=dict(goal=self.goal,at=self.primary.syntax[:250],reported=self.diagnostics[:2],options=options)
        return ('Which ONE dependency would best explain the missing Verus proof? '
                'Return JSON {"read":integer}.\n'+json.dumps(request,ensure_ascii=False))

    @staticmethod
    def region(pos,loop):
        if loop is None:
            return "function"
        if pos<=loop.start_byte:
            return "before loop"
        if pos>=loop.end_byte:
            return "after loop"
        return "inside loop"

    def expand(self,option):
        loop=option.loop
        anchors=[]
        def add(site,role):
            if site is not None and all(site.start!=s.start or site.kind!=s.kind for s,_ in anchors):
                anchors.append((site,role))
        add(self.primary,"reported obligation")
        by_pos={s.start:s for s in self.sites if s.kind=="before"}
        def boundaries(node):
            stmt=next((n for n in dep.enclosing(node) if n.parent and n.parent.type=="block"),None)
            if stmt is None:
                return None,None
            after=next((c.start_byte for c in stmt.parent.named_children
                        if c.start_byte>=stmt.end_byte and c.type not in a.SKIP),stmt.parent.end_byte-1)
            return by_pos.get(stmt.start_byte),by_pos.get(after)
        if loop is not None:
            before,after=boundaries(loop)
            add(before,"loop entry")
            add(after,"normal loop exit")
        for n in option.nodes[:4]:
            before,after=boundaries(n)
            add(after,"value available after this statement")
            if len(anchors)<5:
                add(before,"before defining statement")
        add(self.initial.sites[-1],"related use")
        if loop is not None:
            inside=a.arg(loop,"body")
            for n in inside.named_children:
                if n.type not in a.SKIP:
                    add(by_pos.get(n.start_byte),"iteration entry")
                    break
        anchors=anchors[:7]
        header=loops.analyze(self.search,[],selected=loop) if loop is not None else None
        anchors.sort(key=lambda x:x[0].start)
        slots={}
        relevant=a.logic.words(self.goal+" "+option.name+" "+self.primary.syntax)
        for i,(site,role) in enumerate(anchors):
            n=self.statements.get(site.start)
            snippet=self.statement(n) if n is not None else site.syntax
            snippet=snippet if len(snippet)<=340 else (a.brief(n)[:320] if n is not None else snippet[:320])
            info=dict(role=role,region=self.region(site.start,loop),edit=site.kind,at=snippet)
            if site.head:
                info["inside"]=site.head
            if site.kind=="value":
                info["expected"]=site.shape
            branch=dep.guards(self.index.at(site.start))
            if branch:
                info["branch"]=branch[-2:]
            names=a.logic.words(snippet)|relevant
            info["locals"]=[k for k in site.scope if k in names][:14]
            slots["S"+str(i)]=info
        def rank(items,count):
            return sorted((f for f in items if len(f)<=650),key=lambda f:-len(a.logic.words(f)&relevant))[:count]
        evidence=option.details
        facts=rank(self.entry,3)
        active_goal=self.goal
        if header:
            needs,scope=local.pre.pull(self.search,header,self.verdict["issues"])
            use=next((n for n in needs if n.call in self.primary.syntax),None)
            if use:
                active_goal=use.actual
        if option.kind=="contract":
            symbol=option.name.split("::")[-1]
            roots=[f for f in self.entry if symbol in a.logic.words(f)]
            facts=list(dict.fromkeys(roots+facts))[:3]
            if header and roots:
                selected=use or SimpleNamespace(header=active_goal,next_requirement="")
                clause=cards.definition_fact(self.search,selected,scope,roots=roots)
                if clause:
                    evidence=[evidence[0],clause]
        data=dict(need=active_goal,diagnostics=self.diagnostics[:3],read=option.name,evidence=evidence,
                  requires=facts,ensures=rank(self.posts,2),sites=slots)
        if header:
            existing=[compact(n) for c in loops.loop_clauses(loop,"invariant") for n in c.named_children if n.type not in a.SKIP]
            data["loop"]=dict(guard=header.guard or loop.type,updates=list(header.updates)[:4],
                              invariants=existing[:5],has_measure=header.existing_measure)
        text=json.dumps(data,ensure_ascii=False)
        if len(text)>6500:
            data["evidence"]=[v for v in evidence if len(json.dumps(v,ensure_ascii=False))<=700][:3]
            text=json.dumps(data,ensure_ascii=False)
        if len(text)>6500:
            return None
        prompt=('Supply proof edits for this selected dependency. Return JSON {"sites":{"S0":"Verus statements"},'
                '"invariants":["Boolean expression"],"measure":"only if missing"}. Use the relevant slots only. '
                'At a value slot return its expression; at forall give its proof body. A before slot can start with '
                'a let ghost binding for an observation needed later. Include facts that must survive the loop.\n')
        return local.Task([s for s,_ in anchors],header,prompt+text)
