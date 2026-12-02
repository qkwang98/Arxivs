#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Exact, replayable mutation sequences for ONE arbitrarily shifted ADE height.

This script is independent of any F-polynomial expansion.  Given the
Hernandez--Leclerc case and *absolute* integer values xi(1),...,xi(n), it
constructs the prescribed seed and discovers every finite-type cluster
g-vector using principal-coefficient mutations.  It writes individual
1-based mutation paths and a compact replayable complete walk.

Examples (run from finite_ADE/):
    python finite_ADE_cluster_mutations_any_height_function.py \\
        --case A3_l2 --xi=-5,-4,-3 --out-dir generated --verify
    python finite_ADE_cluster_mutations_any_height_function.py \\
        --case A3_l2 --xi=7,6,7 --out-dir generated --verify

Output directory: <out-dir>/<case>/xi_<absolute-height-values>/
  mutation_sequences.csv       g-vector, 1-based mutation path, terminal col
  mutation_walk.json           replayable single full walk and discovery data
  mutation_summary.json        absolute xi, root order, seed, dimensions

The input values are NOT normalized to xi(1)=0.  Shifting all xi values by
an integer preserves mutations and g-vectors, but shifts Y spectral labels.
No floating-point calculation is involved in the mutations.
"""
from __future__ import annotations

import argparse
import csv
import json
from pathlib import Path

import numpy as np

from finite_ADE_newton_data_any_height_function import (
    RECIPES, parse_xi, walk_discovery_without_F, check_mutation_paths,
    write_csv,
)
import finite_ADE_newton_data_any_height_function as core


def output_folder(out_dir,case,xi):
    # Stable, injective encoding of the ACTUAL (not normalized) height values.
    tag='xi_'+('_'.join(map(str,xi))).replace('-','m')
    return Path(out_dir)/case/tag


def run_one(case,xi,out_dir='generated',seed=1,max_steps=500000,verify=False):
    typ,n,ell,ctype=RECIPES[case]
    xi=parse_xi(','.join(map(str,xi)),typ,n)
    M,mut,fr,_=core.generic_HL_seed(typ,n,ell,xi)
    discovery,walk=walk_discovery_without_F(
        typ,n,ell,xi,ctype,seed=seed,max_steps=max_steps)
    if verify:
        check_mutation_paths(typ,n,ell,xi,discovery,walk)
    folder=output_folder(out_dir,case,xi)
    folder.mkdir(parents=True,exist_ok=True)
    rows=[]
    for g,(step,col) in sorted(discovery.items()):
        m=core.minimal_dominant_from_g(g,typ,n,ell,xi)
        rows.append({
            'g_vector':str(g),
            'highest_l_weight':core.base.monomial_to_string(m),
            'mutation_path_1based':' '.join(map(str,walk[:step])),
            'path_length':step,
            'terminal_column_1based':col,
        })
    write_csv(folder/'mutation_sequences.csv',
              ['g_vector','highest_l_weight','mutation_path_1based',
               'path_length','terminal_column_1based'],rows)
    (folder/'mutation_walk.json').write_text(json.dumps({
        'mutable_indices_0based':mut,
        'walk_1based':walk,
        'discovery_step_and_column':{str(g):list(discovery[g]) for g in sorted(discovery)},
    },separators=(',',':')),encoding='utf-8')
    meta={
        'case':case,'type':typ,'rank':n,'ell':ell,'cluster_type':ctype,
        'xi':list(xi),'xi1':xi[0],
        'normalized_xi':list(x-xi[0] for x in xi),
        'node_order':core.vertex_order(typ,n),
        'rooted_edge_order':core.rooted_edges(typ,n),
        'initial_ice_matrix':M[:,mut].tolist(),
        'mutable_indices_0based':mut,'frozen_indices_0based':fr,
        'cluster_variables_found':len(discovery),
        'expected_cluster_variables':core.base.finite_cluster_variable_count(ctype),
        'mutations_in_walk':len(walk),
        'seed':seed,'path_replay_verified':verify,
        'index_convention':'mutations and terminal columns are 1-based; mutable_indices_0based are zero-based'
    }
    (folder/'mutation_summary.json').write_text(
        json.dumps(meta,indent=2),encoding='utf-8')
    if meta['cluster_variables_found']!=meta['expected_cluster_variables']:
        raise AssertionError('Missing cluster variables')
    print(f"PASS {case} xi={xi} variables={len(discovery)} "
          f"walk={len(walk)} verify={verify} output={folder}",flush=True)
    return meta


def main(argv=None):
    p=argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--case',required=True,choices=sorted(RECIPES))
    p.add_argument('--xi',required=True,
                   help='absolute integer values xi(1),...,xi(n); use --xi=-5,-4,-3 when negative')
    p.add_argument('--out-dir',default='generated')
    p.add_argument('--seed',type=int,default=1)
    p.add_argument('--max-steps',type=int,default=500000)
    p.add_argument('--verify',action='store_true',help='exactly replay each claimed mutation path')
    args=p.parse_args(argv)
    typ,n,ell,ctype=RECIPES[args.case]
    try:
        xi=parse_xi(args.xi,typ,n)
    except ValueError as e:
        p.error(str(e))
    return run_one(args.case,xi,args.out_dir,args.seed,args.max_steps,args.verify)


if __name__=='__main__':
    main()
