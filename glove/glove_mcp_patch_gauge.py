# glove_mcp_patch_gauge.py — Drop-in-Patch: Tool 8 "glove_gauge_strip_search"
# fuer euren glove_mcp_server.py (/home/pat/workspace/math/glove/glove_mcp_server.py).
#
# ANLEITUNG (2 Schritte):
#   1) Kopiere glove_gauge_search.py nach /home/pat/workspace/math/glove/.
#   2) In glove_mcp_server.py:
#        a) TOOLS_MANIFEST += [GAUGE_TOOLS_MANIFEST_ENTRY]      (siehe unten)
#        b) im Dispatcher (tools/call) den Fall "glove_gauge_strip_search"
#           auf GAUGE_DISPATCH_FALL zurueckfuehren (siehe unten).
#      Alternativ ohne Aenderung am Server: glove_gauge_search.py ist selbst
#      ein funktionsfaehiger MCP-stdio-Server:
#        mcpServers: { "glove_gauge": { "command": "python3",
#          "args": ["/home/pat/workspace/math/glove/glove_gauge_search.py",
#                   "--mcp-stdio"] } }
#
# Schnittstelle (identisch zur Engine-Semantik in glove_gauge_search.py):
#   Aufruf ohne "samples" -> Selbsttest (Toy-Grundwahrheit, alle Stufen A-E).
#   Aufruf mit "samples"  -> Ernstfall: E-Stichproben des 2-Time-GPU-Flows
#     [ {"t": 0.31, "E": [re, im]}, ... ] auf dem Streifen Im z = y0,
#     y0 & deg konfigurierbar; Rueckgabe: exakte Brueche, Residuen, Register.

GAUGE_TOOLS_MANIFEST_ENTRY = {
    "name": "glove_gauge_strip_search",
    "description": (
        "Verschobene exp(P(sin z))/tanh(P(sin z))-Gauge-Suchmaschine auf dem "
        "Streifen Im z = y0 != 0: Riccati-Kollaps (E'/E = P'(sin z)·cos z) zieht "
        "rationale Koeffizienten aus Jets/Stichproben; tanh-Gauge mit Branch-"
        "Register (Monodromie-Lock-In per Nearest-Branch-Sweep); Level-1-Anker "
        "liefert a0; emittiert zero-sorry Lean-4-Zertifikat + Registry-Update."
    ),
    "inputSchema": {
        "type": "object",
        "properties": {
            "mode": {"type": "string", "enum": ["exp", "tanh", "both"], "default": "both"},
            "y0": {"type": "number", "default": 0.55},
            "deg": {"type": "integer", "default": 5},
            "samples": {
                "type": "array",
                "description": ("Externe E-Stichproben [{t, E:[re, im]}] vom "
                                "2-Time-Flow (Ernstfall); leer = Selbsttest."),
            },
        },
    },
}

# --- b) Dispatcher-Fall (im tools/call-Zweig von glove_mcp_server.py einfuegen):
GAUGE_DISPATCH_FALL = '''
        elif name == "glove_gauge_strip_search":
            import glove_gauge_search as ggs
            res = ggs.run_spec(params.get("arguments", {}) or {})
            return {"content": [{"type": "text", "text": json.dumps(
                res, indent=2, ensure_ascii=False, default=str)}]}
'''

if __name__ == "__main__":
    print("Patch-Bausteine: GAUGE_TOOLS_MANIFEST_ENTRY + GAUGE_DISPATCH_FALL")
    print("Siehe Dateikopf fuer die 2-Schritte-Anleitung.")
