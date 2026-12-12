"""Add navigation and running heads to the pdfLaTeX manuscript."""
from io import BytesIO
from pathlib import Path
import sys

from pypdf import PdfReader, PdfWriter
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas


ROOT = Path(__file__).resolve().parents[1]
SECTIONS = (
    "Questions and normalization",
    "The main theorem",
    "A single edge increment",
    "The disagreement expansion",
    "The two-sheet identities",
    "Comparison at a root",
    "Zero field and repeated marks",
    "The pinned phase",
    "Cyclic transfer matrices",
    "Coefficients and zero counts",
    "A fibre and pendant edges",
    "The first affected moment",
    "A minimal obstruction",
    "Verification and references",
)


def make_pdf(source, destination):
    base = PdfReader(source)
    if len(base.pages) != len(SECTIONS):
        raise ValueError("Check page breaks before generating the running heads")
    heads = BytesIO()
    canvas = Canvas(heads, pagesize=(612, 792), invariant=1)
    for i, title in enumerate(SECTIONS, start=1):
        canvas.setStrokeColor(HexColor("#AABCC4"))
        canvas.setLineWidth(0.45)
        canvas.line(75, 733, 537, 733)
        canvas.setFillColor(HexColor("#174965"))
        canvas.setFont("Helvetica-Bold", 8)
        canvas.drawString(75, 741, "SOLVED PROBLEMS     /     STATISTICAL MECHANICS")
        canvas.setFont("Helvetica", 8.5)
        canvas.drawRightString(537, 741, title)
        canvas.setFillColor(HexColor("#485C66"))
        canvas.setFont("Times-Italic", 9.5)
        canvas.drawString(75, 41, "Rooted Ising responses on graph covers")
        canvas.setFont("Helvetica", 9)
        canvas.drawRightString(537, 41, f"{i}   /   {len(SECTIONS)}")
        canvas.showPage()
    canvas.save()
    heads.seek(0)
    overlay = PdfReader(heads)
    result = PdfWriter()
    for i, (body, header) in enumerate(zip(base.pages, overlay.pages)):
        page = result.add_page(body)
        page.merge_page(header)
        result.add_outline_item(SECTIONS[i], i)
    result.add_metadata({
        "/Title": "Rooted Ising responses on graph covers",
        "/Author": "Solved problems project",
        "/Subject": "High-field comparisons, cumulants and Lee-Yang zeros",
        "/Creator": "pdfLaTeX, ReportLab and pypdf",
    })
    destination.parent.mkdir(exist_ok=True, parents=True)
    with destination.open("wb") as stream:
        result.write(stream)


if __name__ == "__main__":
    make_pdf(Path(sys.argv[1]), ROOT / "output" / "pdf" / "paper.pdf")
