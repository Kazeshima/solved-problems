"""Draw the three source masks for Figure 1 as a vector PDF (ReportLab)."""

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas


def main():
    c = Canvas("masks.pdf", pagesize=(404, 112), invariant=1, pageCompression=1)
    c.setTitle("Insertion masks for the nineteen-base example")
    c.setAuthor("Automated research contribution")
    ink = HexColor("#192D40")
    color = HexColor("#066963")
    muted = HexColor("#50677A")
    rule = HexColor("#BACAD2")
    light = HexColor("#F0F4F6")
    white = HexColor("#FFFFFF")

    c.setFont("Helvetica-Bold", 9)
    c.setFillColor(muted)
    for x, title in ((43, "Inserted word"), (130, "Base"), (248, "Output"), (365, "Runs")):
        c.drawCentredString(x, 101, title)
    c.setStrokeColor(rule)
    c.setLineWidth(0.65)
    for y in (95, 63, 1):
        c.line(0, y, 404, y)

    for y, base, mask in ((79, "11", "UVUVU"), (47, "11", "UUVVU"), (18, "0011", "VVVVU")):
        c.setFillColor(ink)
        c.setFont("Courier-Bold", 12)
        c.drawCentredString(43, y - 4, "0" * mask.count("U"))
        c.drawCentredString(130, y - 4, base)
        c.setFont("Helvetica-Bold", 11)
        c.drawCentredString(365, y - 4, str(("V" + mask).count("VU")))

        letters = iter(base)
        for i, source in enumerate(mask):
            x = 248 + 22 * (i - 2)
            inserted = source == "U"
            c.setFillColor(color if inserted else light)
            c.rect(x - 10, y - 10, 20, 20, stroke=0, fill=1)
            c.setFillColor(white if inserted else ink)
            c.setFont("Courier-Bold", 12)
            c.drawCentredString(x, y - 3.8, "0" if inserted else next(letters))
    c.showPage()
    c.save()


if __name__ == "__main__":
    main()
