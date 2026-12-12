"""Vector illustration of the five-agent chronological construction."""

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas


def main():
    c = Canvas("schedule.pdf", pagesize=(424, 148), invariant=1, pageCompression=1)
    c.setTitle("Proposal times in a chronological profile")
    c.setAuthor("Automated research contribution")
    ink = HexColor("#192D40")
    teal = HexColor("#066963")
    light = HexColor("#EFF3F6")
    faint = HexColor("#F8F9FA")
    muted = HexColor("#476079")
    rule = HexColor("#B4C7D3")
    pale = HexColor("#D7EBE8")
    white = HexColor("#FFFFFF")

    def label(x, y, text, font, size, colour, centred=False):
        c.setFillColor(colour)
        c.setFont(font, size)
        if centred:
            c.drawCentredString(x, y, text)
        else:
            c.drawString(x, y, text)

    labels = ("P0", "P1", "P2", "P3", "P4")
    for j in range(5):
        label(47 + 35*j, 132, f"R{j}", "Helvetica-Bold", 9, muted, True)
    schedule = {(t % 5, t % 4): t for t in range(12)}
    schedule[2, 4] = 12
    for i, row in enumerate(labels):
        y = 113 - i * 24
        label(13, y-3, row, "Helvetica-Bold", 9, muted, True)
        for j in range(5):
            x = 47 + 35*j
            t = schedule.get((i, j))
            bg = teal if t == 12 else pale if t in (7, 11) else light if t is not None else faint
            c.setFillColor(bg)
            c.rect(x - 16.5, y - 11, 33, 22, stroke=0, fill=1)
            if t is not None:
                label(x, y-4, str(t), "Helvetica-Bold" if t in (7, 11, 12) else "Helvetica",
                      11, white if t == 12 else ink, True)
    c.setLineWidth(0.65)
    c.setStrokeColor(rule)
    c.line(220, 6, 220, 139)
    label(238, 132, "Why P2 can move at time 12", "Helvetica-Bold", 10, ink)
    entries = [
        (7, "P2 proposes to R3.", "R3 holds P2."),
        (11, "P1 proposes to R3.", "R3 replaces P2 with P1."),
        (12, "P2 proposes to R4.", "All receivers are occupied."),
    ]
    for i, (t, first, second) in enumerate(entries):
        y = 109 - i * 42
        c.setFillColor(teal if t == 12 else pale)
        c.rect(238, y-14, 24, 23, stroke=0, fill=1)
        label(250, y-6, str(t), "Helvetica-Bold", 10, white if t == 12 else ink, True)
        label(271, y, first, "Helvetica-Bold", 9, ink)
        label(271, y-12, second, "Helvetica", 9, muted)
    c.showPage()
    c.save()


if __name__ == "__main__":
    main()
