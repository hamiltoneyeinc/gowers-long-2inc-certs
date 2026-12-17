#!/usr/bin/env python3
"""Generate Figures 1 and 2 of paper/main.tex as vector PDFs.

Run from the repository root:

    python3 paper/make_figures.py          # writes paper/figures/*.pdf
    python3 paper/make_figures.py --png    # also writes 300-DPI PNG previews

Every plotted value is read from proofs/lrat_certification_receipts.json or
proofs/non_lrat_logs/chain_dp_5933_summary.json. The check functions compare both files with the
numbers printed in the paper and stop the run on any disagreement. Figures are drawn at their
placed width (6.50 in), so font sizes print at true size.
"""
from __future__ import annotations

import argparse
import json
import math
from collections import Counter
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib import font_manager  # noqa: E402
from matplotlib.ticker import NullFormatter, NullLocator  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "paper" / "figures"
LRAT_PATH = ROOT / "proofs" / "lrat_certification_receipts.json"
DP_PATH = ROOT / "proofs" / "non_lrat_logs" / "chain_dp_5933_summary.json"

WIDTH = 6.50  # inches: US Letter with 1 in side margins

BLACK = "#000000"
GRID = "#5a6772"
# Okabe-Ito colors
BLUE = "#0072B2"
SKY = "#56B4E9"
ORANGE = "#E69F00"
VERMILLION = "#D55E00"
GREEN = "#009E73"

# Numbers printed in the LRAT table of paper/main.tex:
# category -> (targets, exact LRAT bytes, CaDiCaL seconds, cake_lpr seconds)
PAPER_LRAT = {
    "noncubic_le220": (62, 6_343_374, 1.05, 0.35),
    "noncubic_221_600": (231, 4_285_723_080, 988.74, 164.32),
    "cube_le600": (5, 55_431_685, 12.95, 2.27),
    "cube_exact_F8": (1, 80_269_593, 21.55, 3.18),
    "post600_tight": (1, 135_789_357, 38.68, 5.11),
}
PAPER_LRAT_TOTAL_BYTES = 4_563_557_089
PAPER_LRAT_BY_R = {3: 107, 4: 89, 5: 62, 6: 29, 7: 10, 8: 3}
PAPER_NONCUBIC_BY_R = {3: 107, 4: 88, 5: 61, 6: 27, 7: 9, 8: 1}
# Numbers printed for the dynamic program: r -> (boxes, largest volume)
PAPER_DP = {2: (4983, 12960), 3: (755, 2880), 4: (195, 1440)}

plt.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["Liberation Sans", "DejaVu Sans"],
    "mathtext.fontset": "custom",
    "mathtext.rm": "Liberation Sans",
    "mathtext.it": "Liberation Sans:italic",
    "mathtext.bf": "Liberation Sans:bold",
    "mathtext.cal": "Liberation Sans",
    "mathtext.sf": "Liberation Sans",
    "mathtext.tt": "DejaVu Sans",
    "mathtext.fallback": None,
    "font.size": 8.5,
    "axes.titlesize": 9,
    "axes.titlepad": 5,
    "axes.labelsize": 8.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.5,
    "text.color": BLACK,
    "axes.edgecolor": BLACK,
    "axes.labelcolor": BLACK,
    "xtick.color": BLACK,
    "ytick.color": BLACK,
    "axes.linewidth": 0.6,
    "xtick.major.width": 0.6,
    "ytick.major.width": 0.6,
    "xtick.major.size": 3,
    "ytick.major.size": 3,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.axisbelow": True,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})


def require(condition: bool, message: str) -> None:
    if not condition:
        raise SystemExit(f"Receipt check failed: {message}")


def close(a: float, b: float, tolerance: float) -> bool:
    return abs(a - b) <= tolerance + 1e-9


def check_lrat(data: dict) -> list[dict]:
    """Recompute every aggregate that the paper prints from the per-target receipts."""
    boxes = data["boxes"]
    require(len(boxes) == data["total_boxes"] == data["verified_count"] == 300, "300 verified targets")
    require(data["failed_count"] == 0, "no failed target")
    require(data["cadical_version"] == "3.1.0", "CaDiCaL version")
    require(all(box["verified"] is True for box in boxes), "every target is verified")

    for box in boxes:
        r, s, t, length = box["r"], box["s"], box["t"], box["L"]
        name = f"({r},{s},{t};{length})"
        require(3 <= r <= s <= t, f"sorted sides of {name}")
        require(box["V"] == r * s * t, f"volume of {name}")
        require(box["excess"] == length * length - box["V"], f"excess of {name}")
        require(len(box["cnf_sha256"]) == len(box["blrat_sha256"]) == 64, f"digests of {name}")
        if box["category"] == "cube_exact_F8":
            require((r, s, t, length) == (8, 8, 8, 22), "sharpened cube target")
        else:
            require(length == math.isqrt(box["V"]) + 1, f"threshold of {name}")

    require(len({(b["r"], b["s"], b["t"], b["L"]) for b in boxes}) == 300, "300 distinct targets")
    require(len({(b["r"], b["s"], b["t"]) for b in boxes}) == 299, "299 distinct boxes")

    require(set(data["by_category"]) == set(PAPER_LRAT), "category names")
    for category, (count, size, cadical, cake) in PAPER_LRAT.items():
        rows = [box for box in boxes if box["category"] == category]
        stored = data["by_category"][category]
        require(len(rows) == count == stored["total"] == stored["verified"], f"{category}: target count")
        require(sum(box["blrat_bytes"] for box in rows) == size, f"{category}: LRAT bytes")
        require(close(sum(box["cadical_s"] for box in rows), cadical, 0.006), f"{category}: CaDiCaL time")
        require(close(sum(box["cake_lpr_s"] for box in rows), cake, 0.006), f"{category}: cake_lpr time")

    total = sum(box["blrat_bytes"] for box in boxes)
    require(total == data["total_blrat_bytes"] == PAPER_LRAT_TOTAL_BYTES, "total LRAT bytes")
    sum_cadical = sum(box["cadical_s"] for box in boxes)
    sum_cake = sum(box["cake_lpr_s"] for box in boxes)
    require(close(sum_cadical, 1062.97, 0.006) and data["sum_cadical_seconds"] == 1062.97, "total CaDiCaL time")
    require(close(sum_cake, 175.22, 0.006) and data["sum_cake_lpr_seconds"] == 175.22, "total cake_lpr time")
    require(data["wall_seconds"] == 457.03, "wall time")

    require(dict(Counter(box["r"] for box in boxes)) == PAPER_LRAT_BY_R, "targets by smallest side")
    noncubic = Counter(box["r"] for box in boxes if box["category"].startswith("noncubic"))
    require(dict(noncubic) == PAPER_NONCUBIC_BY_R, "non-cubic targets by smallest side")

    smallest = min(boxes, key=lambda box: box["blrat_bytes"])
    largest = max(boxes, key=lambda box: box["blrat_bytes"])
    require(smallest["blrat_bytes"] == 618, "smallest proof")
    require(largest["blrat_bytes"] == 140_416_661, "largest proof")
    require((largest["r"], largest["s"], largest["t"], largest["L"]) == (5, 6, 19, 24), "largest-proof target")
    return boxes


def check_dp(data: dict) -> dict[int, dict]:
    """Check the dynamic-programming summary against the paper."""
    by_r = {int(key): value for key, value in data["by_r"].items()}
    require(data["total_boxes"] == 5933, "5,933 boxes")
    require(data["global_min_slack"] == 0, "global minimum slack")
    require(set(by_r) == set(PAPER_DP), "smallest sides")
    for r, (count, max_volume) in PAPER_DP.items():
        entry = by_r[r]
        require(entry["boxes"] == count, f"r = {r}: box count")
        require(entry["max_volume"] == max_volume, f"r = {r}: largest volume")
        require(entry["min_slack"] == 0, f"r = {r}: minimum slack")
        require(len(entry["sample_tight_boxes"]) == 5, f"r = {r}: five tight samples")
        for side, s, t, length in entry["sample_tight_boxes"]:
            require(side == r and length * length == r * s * t, f"tight sample ({side},{s},{t};{length})")
    require(sum(entry["boxes"] for entry in by_r.values()) == data["total_boxes"], "box counts add up")
    return by_r


def add_axes_inches(fig, left: float, bottom: float, width: float, height: float):
    """Add axes at a position given in inches."""
    fig_w, fig_h = fig.get_size_inches()
    return fig.add_axes([left / fig_w, bottom / fig_h, width / fig_w, height / fig_h])


def add_grid(ax, axis: str = "y") -> None:
    ax.grid(axis=axis, linestyle="--", linewidth=0.5, color=GRID, alpha=0.35)


def save(fig, name: str, png: bool) -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    pdf_path = OUT / f"{name}.pdf"
    fig.savefig(pdf_path, metadata={"CreationDate": None})
    print(f"Generated {pdf_path.relative_to(ROOT)}")
    if png:
        png_path = OUT / f"{name}.png"
        fig.savefig(png_path, dpi=300)
        print(f"Generated {png_path.relative_to(ROOT)}")
    plt.close(fig)


def fig1_lrat_certificates(boxes: list[dict], png: bool) -> None:
    height = 3.05
    fig = plt.figure(figsize=(WIDTH, height))

    # (a) Proof size against volume, one marker per certified target.
    styles = [
        ("noncubic_le220", "Non-cubic, V ≤ 220", "o", SKY, 3.4),
        ("noncubic_221_600", "Non-cubic, 221 ≤ V ≤ 600", "o", BLUE, 3.4),
        ("cube_le600", "Cubes, n = 4 to 8", "s", ORANGE, 5.0),
        ("cube_exact_F8", "(8, 8, 8) at L = 22", "D", VERMILLION, 5.0),
        ("post600_tight", "(6, 8, 13) at L = 25", "^", GREEN, 5.8),
    ]
    ax = add_axes_inches(fig, 0.82, 0.48, 3.20, 1.82)
    ax.set_yscale("log")
    handles = []
    for order, (category, label, marker, color, size) in enumerate(styles):
        rows = [box for box in boxes if box["category"] == category]
        (handle,) = ax.plot(
            [box["V"] for box in rows], [box["blrat_bytes"] for box in rows], linestyle="none",
            marker=marker, markersize=size, markerfacecolor=color, markeredgecolor=BLACK,
            markeredgewidth=0.35, label=f"{label} ({len(rows)})", zorder=3 + order,
        )
        handles.append(handle)
    for volume in (220, 600):
        ax.axvline(volume, linestyle="--", linewidth=0.8, color=BLACK, zorder=1)
    ax.text(212, 6e8, "V = 220", ha="right", va="top")
    ax.text(592, 5e2, "V = 600", ha="right", va="bottom")
    ax.set_xlim(0, 650)
    ax.set_xticks(range(0, 601, 100))
    ax.set_ylim(3e2, 1e9)
    ax.set_yticks([1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9])
    ax.set_yticklabels(["1 kB", "10 kB", "100 kB", "1 MB", "10 MB", "100 MB", "1 GB"])
    ax.yaxis.set_minor_locator(NullLocator())
    ax.yaxis.set_minor_formatter(NullFormatter())
    ax.set_xlabel("Box volume V = rst")
    ax.set_ylabel("Binary LRAT proof size")
    ax.set_title(f"(a) Proof size of all {len(boxes)} targets")
    add_grid(ax)
    fig.legend(
        handles=handles, loc="center", bbox_to_anchor=(0.5, 2.82 / height), ncol=3, frameon=False,
        handlelength=1.0, handletextpad=0.4, columnspacing=1.3, labelspacing=0.35, borderpad=0,
    )

    # (b) Targets by smallest side.
    sides = sorted({box["r"] for box in boxes})
    total = Counter(box["r"] for box in boxes)
    noncubic = Counter(box["r"] for box in boxes if box["category"].startswith("noncubic"))
    other = {r: total[r] - noncubic[r] for r in sides}
    ax = add_axes_inches(fig, 4.72, 0.48, 1.68, 1.82)
    ax.bar(sides, [noncubic[r] for r in sides], width=0.66, color=BLUE, edgecolor=BLACK, linewidth=0.6,
           label="Non-cubic, V ≤ 600", zorder=2)
    ax.bar(sides, [other[r] for r in sides], bottom=[noncubic[r] for r in sides], width=0.66, color=ORANGE,
           edgecolor=BLACK, linewidth=0.6, label="Other targets", zorder=2)
    for r in sides:
        ax.text(r, total[r] + 2, str(total[r]), ha="center", va="bottom")
    ax.set_xlim(2.4, 8.6)
    ax.set_xticks(sides)
    ax.set_ylim(0, 140)
    ax.set_yticks([0, 25, 50, 75, 100, 125])
    ax.tick_params(axis="x", length=0)
    ax.set_xlabel("Smallest side r")
    ax.set_ylabel("Certified targets")
    ax.set_title("(b) Targets by side")
    add_grid(ax)
    ax.legend(loc="upper right", frameon=False, handlelength=0.9, handletextpad=0.4, labelspacing=0.25,
              borderaxespad=0.0, borderpad=0)
    save(fig, "fig1_lrat_certificates", png)


def fig2_chain_dp(by_r: dict[int, dict], png: bool) -> None:
    fig = plt.figure(figsize=(WIDTH, 2.50))
    colors = {2: SKY, 3: ORANGE, 4: GREEN}
    sides = sorted(by_r)

    # (a) Number of boxes solved exactly, with the largest volume reached.
    ax = add_axes_inches(fig, 0.52, 0.48, 2.80, 1.72)
    widest = max(entry["boxes"] for entry in by_r.values())
    for row, r in enumerate(sides):
        entry = by_r[r]
        ax.barh(row, entry["boxes"], height=0.56, color=colors[r], edgecolor=BLACK, linewidth=0.6, zorder=2)
        label = f"{entry['boxes']:,} boxes, V ≤ {entry['max_volume']:,}"
        if entry["boxes"] == widest:
            ax.text(entry["boxes"] - 90, row, label, ha="right", va="center", zorder=3)
        else:
            ax.text(entry["boxes"] + 90, row, label, ha="left", va="center", zorder=3)
    ax.set_yticks(range(len(sides)))
    ax.set_yticklabels([f"r = {r}" for r in sides])
    ax.tick_params(axis="y", length=0)
    ax.set_ylim(len(sides) - 0.5, -0.5)
    ax.set_xlim(0, 5200)
    ax.set_xticks(range(0, 5001, 1000))
    ax.set_xticklabels([f"{tick:,}" for tick in range(0, 5001, 1000)])
    ax.set_xlabel("Boxes solved exactly")
    ax.set_title(f"(a) Coverage, {sum(e['boxes'] for e in by_r.values()):,} boxes")
    add_grid(ax, "x")

    # (b) Archived tight boxes. Marker sizes are nested because some boxes share (V, L).
    ax = add_axes_inches(fig, 3.98, 0.48, 2.40, 1.72)
    grid = [6.0 * step for step in range(101)]
    ax.plot(grid, [math.sqrt(value) for value in grid], color=BLACK, linewidth=0.9, label="L = √V", zorder=2)
    markers = {2: ("o", 9.0), 3: ("s", 5.8), 4: ("D", 3.0)}
    for r in sides:
        marker, size = markers[r]
        rows = by_r[r]["sample_tight_boxes"]
        ax.plot([a * s * t for a, s, t, _ in rows], [length for *_, length in rows], linestyle="none",
                marker=marker, markersize=size, markerfacecolor=colors[r], markeredgecolor=BLACK,
                markeredgewidth=0.6, label=f"r = {r} ({len(rows)} boxes)", zorder=2 + r)
    ax.set_xlim(0, 620)
    ax.set_xticks(range(0, 601, 100))
    ax.set_ylim(0, 27)
    ax.set_yticks([0, 5, 10, 15, 20, 25])
    ax.set_xlabel("Box volume V = rst")
    ax.set_ylabel("Exact maximum length L")
    ax.set_title("(b) Archived boxes with L² = V")
    add_grid(ax)
    ax.legend(loc="lower right", frameon=False, handlelength=1.4, handletextpad=0.5, labelspacing=0.3,
              borderaxespad=0.2, borderpad=0)
    save(fig, "fig2_chain_dp", png)


def main() -> None:
    parser = argparse.ArgumentParser(description="Generate the vector figures of paper/main.tex")
    parser.add_argument("--png", action="store_true", help="also write 300-DPI PNG previews")
    args = parser.parse_args()

    for family in ("Liberation Sans", "DejaVu Sans"):
        font_manager.findfont(family, fallback_to_default=False)  # raises ValueError if absent

    boxes = check_lrat(json.loads(LRAT_PATH.read_text(encoding="utf-8")))
    by_r = check_dp(json.loads(DP_PATH.read_text(encoding="utf-8")))
    print("Receipt checks passed: 300 LRAT targets on 299 boxes; 5,933 dynamic-programming boxes")
    fig1_lrat_certificates(boxes, args.png)
    fig2_chain_dp(by_r, args.png)


if __name__ == "__main__":
    main()
