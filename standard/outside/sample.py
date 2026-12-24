#!/usr/bin/env python3
"""Draw questions from DeepMind's generator and keep its answers apart.

    PYTHONHASHSEED=0 python sample.py GENERATOR SEED COUNT FOLDER

GENERATOR is a checkout of google-deepmind/mathematics_dataset, used as it is.
Every module starts from its own seed, so a module's questions do not depend
on the others.
"""
import itertools
import json
import os
import random
import sys

if os.environ.get("PYTHONHASHSEED") != "0":
    raise SystemExit("set PYTHONHASHSEED=0, since the generator iterates over sets")
source, seed, count, folder = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
sys.path.insert(0, source)

import numpy
import sympy.core.random
from absl import flags
from mathematics_dataset import generate
from mathematics_dataset.modules import modules
from mathematics_dataset.util import composition

# A set of entities is ordered by memory address. Creation order repeats.
created = itertools.count()
initialize = composition.Entity.__init__


def numbered(entity, *args, **kwargs):
    entity.number = next(created)
    initialize(entity, *args, **kwargs)


composition.Entity.__init__ = numbered
composition.Entity.__hash__ = lambda entity: entity.number

flags.FLAGS(["sample"])
splits = {"train": modules.train(generate._make_entropy_fn(0, 1)), "extrapolate": modules.test_extra()}
os.makedirs(folder, exist_ok=True)
with open(f"{folder}/questions.jsonl", "w") as questions, open(f"{folder}/published.jsonl", "w") as published:
    for split, areas in splits.items():
        for area, name in ((a, n) for a in sorted(areas) for n in sorted(areas[a])):
            random.seed(f"{seed}/{split}/{area}__{name}")
            numpy.random.seed(random.getrandbits(32))
            sympy.core.random.seed(random.getrandbits(32))
            for index in range(count):
                problem, _ = generate.sample_from_module(areas[area][name])
                key = f"{split}/{area}__{name}/{index}"
                print(json.dumps({"id": key, "question": str(problem.question)}), file=questions)
                print(json.dumps({"id": key, "answer": str(problem.answer)}), file=published)
