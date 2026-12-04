"""Allocate the read packet across the model's requested symbols before adding alternatives."""
import re
from itertools import zip_longest

import prefetched_contract_dialogue as prefetch


class Task(prefetch.Task):
    def __init__(self, view):
        super().__init__(view)
        self.by_name = {}
        for entry in self.index.rows:
            self.by_name.setdefault(entry.name, []).append(entry)
        self.texts = {entry.path + "\n" + entry.content: entry for entry in self.index.rows}

    def alternatives(self, query):
        identifiers = re.findall(r"[A-Za-z_]\w*", query)
        exact = []
        for name in identifiers:
            if name in self.by_name and (query.strip() == name or len(name) > 3):
                exact.extend(self.by_name[name])
        if exact:
            exact.sort(key=lambda e: (e.library, e.path not in query, len(e.content)))
            return list(dict.fromkeys(e.path + "\n" + e.content for e in exact))
        return self.index.lookup(query, 4500, 4).split("\n\n")

    def resolve(self, queries, diag):
        domains = [self.alternatives(q) for q in dict.fromkeys(queries) if q.strip()]
        diagnostic = self.index.lookup(diag, 1500, 2).split("\n\n") if diag else []
        # Round-robin by retrieval rank gives every requested symbol a primary candidate.
        ordered = [entry for level in zip_longest(*domains) for entry in level if entry]
        prior = [entry for entry in self.seen_records if entry in self.texts and self.texts[entry].name in diag]
        selected = prefetch.fit((x for x in [*ordered, *diagnostic, *prior] if x not in self.initial_records), 4500)
        self.seen_records = selected
        return "\n\n".join(selected)

