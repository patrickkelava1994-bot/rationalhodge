if name == "glove_wasm_hypergraph_dijkstra_collapse":
    from orchestrate_wasm_quotient_hypergraph import Argon10TriageScorer, exact_q_hypergraph_dijkstra_verifier
    # Accepts custom {"num_quotients", "streams", "hyperedges", "target_goal_mask_str"} or runs the 4 default episodes
    subprocess.run(["python3", str(THIS_DIR / "orchestrate_wasm_quotient_hypergraph.py")], check=True)
    return json.loads((THIS_DIR / "wasm_quotient_hypergraph_report.json").read_text(encoding="utf-8"))