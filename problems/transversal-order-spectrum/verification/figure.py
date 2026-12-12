"""Draw the three seven-qubit phase graphs as a vector figure for paper.tex."""

import json
from pathlib import Path

from reportlab.lib.colors import HexColor, white
from reportlab.pdfgen.canvas import Canvas

ROOT = Path(__file__).resolve().parents[1]
INK = HexColor("#16334A")
TEAL = HexColor("#006A70")
GOLD = HexColor("#A45117")
GRAY = HexColor("#BBCBD2")


def draw():
    rows = json.loads((ROOT / "data" / "extremes.json").read_text(encoding="utf-8"))
    models = [r for r in rows if r["n"] == 7 and "signs" in r]
    coords = [
        [(49, 48), (17, 64), (17, 32), (49, 77), (102, 48), (76, 48), (134, 64), (134, 32)],
        [(70, 67), (70, 32), (42, 49), (135, 77), (99, 49), (127, 49), (15, 67), (15, 32)],
        [(54, 60), (76, 60), (10, 60), (32, 60), (98, 60), (140, 32), (76, 32), (120, 60)],
    ]
    c = Canvas("phase-graph.pdf", pagesize=(468, 122), invariant=1, pageCompression=1)
    c.setTitle("Seven-qubit phase constraints")
    c.setAuthor("Automated research contribution")
    for x in (156, 312):
        c.setStrokeColor(GRAY)
        c.setLineWidth(0.5)
        c.line(x, 24, x, 118)
    for k, (row, pos) in enumerate(zip(models, coords, strict=True)):
        c.saveState()
        c.translate(156*k+2, 0)
        c.setFillColor(INK)
        c.setFont("Helvetica-Bold", 10)
        c.drawCentredString(76, 106, ["Order 17, type A", "Order 17, type B", "Order 18"][k])
        c.setFont("Helvetica", 9)
        c.drawCentredString(76, 93, f"Squared signature   {row['signature_squared']}")
        for key in ("opposite", "equal"):
            c.setStrokeColor(TEAL if key == "opposite" else GOLD)
            c.setDash([] if key == "opposite" else [3, 2])
            c.setLineWidth(1.45)
            for i, j in row[key]:
                c.line(*pos[i], *pos[j])
        c.setDash([])
        c.setStrokeColor(INK)
        c.setLineWidth(0.9)
        c.setFont("Helvetica-Bold", 9)
        for i, ((x, y), sign) in enumerate(zip(pos, row["signs"], strict=True)):
            c.setFillColor(white if sign == 1 else INK)
            c.circle(x, y, 7.3, stroke=1, fill=1)
            c.setFillColor(INK if sign == 1 else white)
            c.drawCentredString(x, y - 3.2, str(i))
        c.restoreState()
    c.setFont("Helvetica", 9)
    c.setFillColor(INK)
    for x, color, label in ((37, TEAL, "opposite phases"), (163, GOLD, "equal phases")):
        c.setStrokeColor(color)
        c.setLineWidth(1.45)
        c.setDash([] if color == TEAL else [3, 2])
        c.line(x, 8, x + 17, 8)
        c.drawString(x + 22, 5, label)
    c.setDash([])
    c.setStrokeColor(INK)
    c.setLineWidth(0.9)
    c.setFillColor(white)
    c.circle(288, 8, 3.5, stroke=1, fill=1)
    c.setFillColor(INK)
    c.circle(299, 8, 3.5, stroke=1, fill=1)
    c.drawString(309, 5, "one choice of signs (+, -)")
    c.showPage()
    c.save()


if __name__ == "__main__":
    draw()
