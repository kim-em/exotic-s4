#!/usr/bin/env python3
"""Render the kernel inventory from admissions.lean and a snapshot of open PRs."""

import argparse
from collections import defaultdict
from dataclasses import dataclass
import json
from pathlib import Path


@dataclass(frozen=True)
class Entry:
    trl: int
    paper: str
    owner: str
    prs: tuple[int, ...] = ()
    note: str = ""


PROJECT = "ExoticS4."
HEADLINE = PROJECT + "smooth_poincare_dimension_four_false"
DETECTION = PROJECT + "exists_detectionSetup"
EXTERNAL = PROJECT + "Characters.External."
RW = PROJECT + "Movie.SphericalCobordism."
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
URL = "https://github.com/kim-em/exotic-s4/pull/"

# Ownership applies to the specified handoff, even where a PR supplies only one local piece.
# An audit or a related development does not by itself claim the statement of an external lemma.
NAMED = {
    DETECTION: Entry(2, "X 269–293, 8156–8180; F 237–286", "U17", (796,),
                     "Joint complex-field witness. The fixed-pair constructors are conditional."),
    PROJECT + "exists_derivedGluingTheory": Entry(3, "F 237–266, 1181–1546", "U08 / U01 / U17",
                     (779, 702, 800), "Standalone C3 route. Disc turns and all-ball marking must agree."),
    PROJECT + "exists_annularComparison": Entry(3, "X 1742–1816, 3890–4012; F 237–266", "annular / k9",
                     (794, 741, 771), "Standalone C9 route. Geometric meridional comparison over the same disks."),
    EXTERNAL + "matchingSurface_not_uniruled": Entry(6, "X 1236–1265, 1308–1309", "S3-02 / n02c",
                     note="Degree-36 rigidity by the Weierstrass pole tests. Direct caller is MatchingTrace.lean."),
    PROJECT + "Characters.Marking.card_pin_tests_of_curve_count": Entry(
        3, "X 1523–1545", "S3-08 / n08b", (),
        "Proved conditional count. The mod-41 slice and its uniform curve estimate remain inputs."),
    EXTERNAL + "zariski_dense_SL2": Entry(6, "X 1195–1207", "n15b", (),
                     "Proved by finite trace coordinates, torus interpolation and the S3-15 mixing argument."),
    PROJECT + "Characters.Marking.exists_pin_projective_prescriptions": Entry(
        6, "X 1537–1558, 1591–1603", "S3-13d / n13d", (),
        "Simultaneous word prescriptions on the opened slice over distinct odd test degrees. "
        "The uniform lower count, residue realization and small-orbit exclusions are hypotheses."),
    PROJECT + "exists_annularTheory": Entry(3, "X 1742–1816", "annular / k9", (794, 741),
                     "Projection of the standalone C9 scaffold."),
    PROJECT + "GComplex.BrundanStroppelBound": Entry(4, "X 3980–4012, 4062–4067", "U14 / k9",
                     (776, 731, 771), "Predicate and paper-route input. The four-foot model is proved in #683. The general bound is still a hypothesis."),
    EXTERNAL + "longitude_trace_ne": Entry(6, "X 1088–1100", "U04 / R09", (),
                     "Proved using an explicit point on the double-twist curve."),
    PROJECT + "Characters.DoubleTwist.rational_constant": Entry(6, "X 1068–1078, 1282–1284", "U04 / pw", (),
                     "Macasieb–Petersen–van Luijk consequence, proved via the hyperelliptic model and Lüroth."),
    RW + "glue_mk_of_substitution": Entry(6, "F 1294–1303; Ren–Willis 357–367", "U01 / k1d", (),
                     "Ren–Willis Prop. 2.6, proved on actual supplied grafts. Geometric evaluation remains C3/C5a."),
    RW + "ballEquiv_glue": Entry(6, "F 1294–1303; Ren–Willis 362–367", "U01 / k1d", (),
                     "Ren–Willis Prop. 2.6, proved for a supplied `LasagnaAlgebra`."),
    PROJECT + "Skein.ballEquiv": Entry(6, "F 1294–1303; Ren–Willis 362–367", "lasagna / k1d", (),
                     "Morrison–Walker–Wedrich radial evaluation and inverse, proved for C5."),
    PROJECT + "LasagnaTheory.sphere_rank": Entry(6, "X 281–293; F 199–210", "lasagna / endgame", (),
                     "Morrison–Walker–Wedrich sphere computation in the form used by MAIN, proved for C5."),
    PROJECT + "LasagnaTheory.invariance": Entry(6, "X 281–293; F 199–210", "lasagna / endgame", (),
                     "Skein invariance proved from the signed filling relations."),
    PROJECT + "KnotBarSphere.homotopyEquiv_sphere": Entry(6, "X 889–907", "homotopy-sphere / mfdseam", (),
                     "Recognition from simple connectivity and Euler characteristic, using the homotopy formulation."),
    PROJECT + "DerivedGluingTheory.ofKhovanov": Entry(6, "F 237–287, 1287–1302", "U01 / U08", (800, 779),
                     "Conditional assembly landed in #702. Needs the actual disk marking, readings and laws."),
    PROJECT + "DiskBallEvaluator.markingOfKhovanov": Entry(6, "F 1294–1302", "U01 / U17", (800,),
                     "Proved from `grade` and `represents` for every ball of the shared evaluator."),
    PROJECT + "DetectionSetup.torus_detection": Entry(6, "X 269–272, 8156–8180", "U17 / U10", (),
                     "Conditional detection on one setup."),
    PROJECT + "DetectionSetup.rational_torusPairs_linearIndependent": Entry(6, "X 273–280, 8156–8173", "U17 / U01", (),
                     "Conditional rational independence using scalar extension on these fillings."),
    PROJECT + "DetectionSetup.isEmpty_diffeo": Entry(6, "X 281–293", "U17 / endgame", (),
                     "Conditional obstruction to a diffeomorphism."),
}

INTEGRATION = Entry(2, "X 269–280, 8156–8180; F 275–280", "U17", (796,), "Joint compatibility")
C3 = Entry(3, "F 1181–1546", "U08 / U01 / U17", (779, 702, 800), "C3 signed disk marking")
C5 = Entry(3, "F 199–210, 1272–1306; X 273–293", "U01", (702, 800), "C5a geometric algebra")
C6 = Entry(3, "X 451–963", "mfdbar / mfdseam / mfdpi1", (799, 783, 767, 724), "C6 marked manifold")
C7 = Entry(4, "X 951–1629", "U04", (785, 754), "C7 matched pin")
C8 = Entry(3, "F 267–280; X 1984–2028, 8164–8171", "U02", (775,), "C8 fixed-cut evaluation")
C9 = Entry(3, "X 1742–1816, 3890–4012", "annular / k9", (794, 741, 771), "C9 annular realization")
WIDTH = Entry(3, "F 2456–2499, 3001–3179; X 1984–2253", "U06 / U05", (778, 784, 802), "Marked width zero and fractions")
NEUTRAL = Entry(3, "F 3235–3513; X 2254–3193", "U09", (753, 758, 728), "Neutral sewing and charges")
MIDDLE = Entry(4, "X 3194–3777, 8164–8173", "U10 / U02", (773, 739, 688, 775), "Middle comparison and paired caps")
SWEEP = Entry(3, "F 1614–1801, 2055–2171, 2245–2499, 3088–3158", "U05", (802, 784, 762), "Actual sweep operations")
POLYGON = Entry(4, "X 4971–5470, 5840–6010, 6090–6523", "U11 / U10", (757, 730, 773), "Polygon cap and scalar chart")
JETS = Entry(3, "X 5454–5721, 6042–6082, 8003–8038", "U03 / U13", (768, 750, 726), "Geometric first jets and boundary strictness")
PAGE = Entry(4, "X 5762–5839, 6741–7632", "U12", (795, 786), "Pointed resolutions and placed tests")
SECTORS = Entry(4, "X 7624–7632, 7954–8155", "U13 / U03", (726, 768), "Omitted seam and sector comparisons")
ANNULAR_BOUND = Entry(4, "X 3980–4127", "U14 / k9", (776, 731, 771), "Paper route to planar Hom concentration")
GENERIC = Entry(6, "F 353–376, 777–825, 2904–3048", "inherited from enclosing handoff", (),
                "Generic dg data and laws, assembled for each concrete instance")

RECORDS = {
    "DetectionSetup": INTEGRATION,
    "DerivedGluingTheory": C3, "CoherentDiskAlgebra": C3,
    "ClosedDiskMovies": C3, "DiskBallEvaluator": C3, "SignedBallMarking": C3,
    "Gl2DiskTheory": Entry(6, "F 1181–1247", "disk / U08", (), "Matching-object model exists"),
    "FaceTheory": Entry(3, "F 237–266, 313–376, 922–996", "U08 / U02", (779, 775), "Geometric face and lifted objects"),
    "ClosedEvaluation": C8, "MarkedCutCaps": C8, "FacePieceTheory": C8, "Excision": C8,
    "BarGroups.MarkedEquiv": C6, "SphereGroupMarking": C6, "TorusCap": C6,
    "RationalFillingComparison": Entry(3, "X 269–280, 8156–8159; F 199–210", "U01 / U17", (702, 800, 796),
                                       "Scalar extension on the actual rational fillings"),
    "CapLift": Entry(3, "X 8164–8169; F 220–228, 275–280", "U02 / U17", (775,), "Supported integral lift"),
    "BasedPageLoops": Entry(3, "X 1997–2004", "U04 / U06", (785, 778), "Actual based external loops"),
    "InitialPageMarking": WIDTH, "MarkedInitialSewing": WIDTH, "PageFractionMap": WIDTH,
    "DetectionPageSewing": Entry(3, "F 275–280, 3118–3158; X 1998–2028, 8160–8173", "U06 / U17", (778, 796),
                                  "Same fractions, cap maps and width-zero bar"),
    "VacuumPinAction": WIDTH, "VacuumSewing": MIDDLE,
    "PolygonTraceLocalization": POLYGON, "PolygonData": POLYGON, "PolygonModule": POLYGON,
    "FinalSewingComparison": SECTORS, "PageEstimate": SECTORS, "CellResolution": PAGE,
    "PlanarHom.CutComplexTensorModel": ANNULAR_BOUND, "AnnularCutModel": ANNULAR_BOUND,
    "Movie.SphericalCobordism": C5,
}

# More specific owners and line ranges within the three large construction interfaces.
FIELD_RULES = {
    "DetectionSetup": {
        "p₁ p₂ prime₁ prime₂ distinct five_le₁ five_le₂ pin pin_bar loops": C7,
        "sphere groups": C6, "cutEvaluation lifts sewing eval_eq": C8,
        "ordinary": RECORDS["RationalFillingComparison"],
        "pageSewing pinAction": WIDTH, "annular annularComparison annular_eq annularComparison_eq": C9,
        "polygon traceLocalization": POLYGON, "page": PAGE, "finalComparison": SECTORS,
    },
    "VacuumSewing": {
        "eval": C8, "sweepGeometry sweeps extWord capWord torus_sweep": SWEEP,
        "pageMarking initialSewing colorY colorPage toIni locEnd vacuumAction vacuumAction_X pinned": WIDTH,
        "thm_5A": Entry(3, "X 2032–2253; F 3001–3179", "U06", (778,),
                        "One-color marked width-zero inclusion must be a quasi-isomorphism"),
        "W zeroToW torusBand line thm_5B_generate thm_5B_orthogonal Charge chargeGroup We incl0 proj0 prop_5_4": NEUTRAL,
    },
    "MatchedPinData": {
        "jacobian": Entry(4, "X 1153–1207", "U04 / R09", (754,), "Density and actual matched Jacobian"),
    },
    "MatchedPin": {
        "rigid": Entry(4, "X 1208–1313", "n02e / pw", (964,),
                       "Proved by rigid_of_marked_satellites from the marked presentations and open pin data"),
        "marking": Entry(4, "X 1456–1629", "U04 / mfdbar", (785, 754, 799), "Narrow marking on the same geometric splitting"),
    },
    "KnotBarSphere": {
        "X o cutY": Entry(3, "X 457–462, 711–715; F 254–274", "mfdseam / mfdbar", (783, 724), "Closed smooth union and cut"),
        "cap cap_pos cap_disjoint": Entry(4, "X 658–715", "mfdseam", (783,), "Four geometric caps"),
        "exterior_free simplyConnected euler": Entry(4, "X 705–715, 815–907", "mfdpi1 / mfdseam", (767, 783), "C6 topology of the actual union"),
        "companion₁ companion₂": Entry(4, "X 926–963", "mfdbar / U04", (785, 799), "Signed companions at the prescribed primes"),
    },
    "PageEstimate": {
        "R3o pt3o omit3o kO3 kO3_closed kO3_deg omit3o_pt kO3_eq pageGeometry pageTests resK resCone": PAGE,
        "invertedSlotJets f1AxisSewing f1CuffSewing f2ZeroSewing f2OneSewing f2TwoSewing": JETS,
        "volume_fixes_kO": Entry(3, "X 8095–8127", "U13 / U11", (726, 757), "Geometric push-off for the empty class"),
    },
    "PolygonModule": {
        "slotFirstJet boundaryFirstJet": JETS,
        "annular annularTie": C9,
        "sectors volume": SECTORS,
    },
}

FILE_RULES = (
    ("Paper/Manifold/", C6), ("Paper/Construction.lean", C6),
    ("Paper/MatchedPin.lean", C7), ("Lib/Algebra/Trace.lean", C7),
    ("Lib/Gluing/Sweep", SWEEP), ("Lib/Gluing/CutGeometry.lean", C8),
    ("Lib/Lasagna/", C5), ("Lib/Interfaces/Gl2Movie.lean", C5), ("Lib/Interfaces/", C6),
    ("Paper/Annular", C9), ("Lib/Annular/", C9),
    ("Paper/Handles/", JETS), ("Paper/PageEstimate/", PAGE),
    ("Paper/Survival/ProductCap.lean", MIDDLE),
    ("Lib/Homological/", GENERIC), ("Lib/Strict/", GENERIC),
)


def entry_for(record, field, path):
    for names, entry in FIELD_RULES.get(record, {}).items():
        if field in names.split():
            return entry
    if record in RECORDS:
        return RECORDS[record]
    for prefix, entry in FILE_RULES:
        if path.removeprefix("ExoticS4/").startswith(prefix):
            return entry
    return Entry(2, "Review needed", "UNOWNED", note="New interface outside the recorded ownership rules")


def short(name):
    return name.removeprefix(PROJECT)


def file_link(location, label=None):
    if not location.startswith("ExoticS4/"):
        return f"`{location}`" if location != "-" else "Lean kernel"
    path, sep, line = location.partition(":")
    return f"[`{label or location.removeprefix('ExoticS4/')}`](../{path}{'#L' + line if sep else ''})"


def pr_link(number):
    return f"[#{number}]({URL}{number})"


def activity(entry, open_prs):
    active = [pr_link(n) for n in entry.prs if n in open_prs]
    if active:
        return "Yes, scoped work " + ", ".join(active)
    if entry.owner == "UNOWNED":
        return "No proof claim"
    if entry == GENERIC:
        return "Via enclosing handoff"
    return "No matching open PR in snapshot"


def render(inventory, open_prs, revision, date):
    axioms = defaultdict(set)
    locations = {}
    sorries = defaultdict(set)
    fields = defaultdict(list)
    for line in inventory.splitlines():
        match line.split("\t"):
            case ["axiom", root, decl, location]:
                axioms[root].add(decl)
                locations.setdefault(decl, location)
            case ["root", decl, location]:
                locations[decl] = location
            case ["sorry", root, decl, location]:
                sorries[root].add(decl)
                locations[decl] = location
            case ["field", scope, parent, decl, location, use]:
                field = decl.removeprefix(parent + ".")
                entry = entry_for(short(parent), field, location)
                fields[(scope, parent, entry)].append((field, location, use))
            case _:
                raise ValueError(f"Unrecognized Lean output: {line}")
    if HEADLINE not in axioms or not fields:
        raise ValueError("Incomplete Lean inventory")

    rows = []
    unowned = set()

    def row(name, source, entry, status, activity_label=None):
        if entry.owner == "UNOWNED":
            unowned.add(name)
        rows.append((entry.trl, name, source, entry.paper, entry.owner,
                     activity_label or activity(entry, open_prs), status))

    for decl in sorted(set(NAMED) | set().union(*sorries.values())):
        entry = NAMED.get(decl, Entry(2, "Review needed", "UNOWNED"))
        if decl not in locations:
            raise ValueError(f"Lean inventory did not include {decl}")
        if decl in sorries[HEADLINE]:
            kind = "Headline `sorry`"
        elif any(decl in sites for sites in sorries.values()):
            kind = "Paper route `sorry`"
        elif sorries[decl]:
            kind = "Inherits `sorryAx`"
        elif decl.endswith("BrundanStroppelBound"):
            kind = "Paper route hypothesis"
        else:
            kind = "Proved or constructed"
        row(f"`{short(decl)}`", file_link(locations[decl]), entry, f"{kind}. {entry.note}")

    for axiom in sorted(set().union(*axioms.values())):
        if axiom == "sorryAx":
            continue  # Attributed to its direct use above.
        core = axiom in STANDARD
        entry = Entry(6, "Lean foundations", "Lean core") if core else Entry(2, "Review needed", "UNOWNED")
        scope = "Headline" if axiom in axioms[HEADLINE] else "Paper route"
        row(f"`{axiom}`", file_link(locations[axiom]), entry, f"{scope} kernel axiom", "Built in" if core else None)

    for (scope, parent, entry), members in fields.items():
        source_files = sorted({loc.partition(":")[0] for _, loc, _ in members})
        source = ", ".join(file_link(path) for path in source_files)
        links = ", ".join(file_link(loc, f"{field}:{loc.rpartition(':')[2]}")
                          + ("†" if use == "referenced" else "") for field, loc, use in members)
        kind = "Joint fields" if scope == "joint" else "Paper route fields"
        row(f"`{short(parent)}`<br>{links}", source, entry, f"{kind}. {entry.note}.")

    count = sum(map(len, fields.values()))
    kernel = ", ".join(f"`{name}`" for name in sorted(axioms[HEADLINE]))
    direct = ", ".join(f"`{short(name)}`" for name in sorted(sorries[HEADLINE])) or "none"
    lines = [
        "# Admissions behind smooth 4D Poincaré", "",
        f"Audit of [`{revision[:12]}`](https://github.com/kim-em/exotic-s4/commit/{revision}) and open PRs on {date} UTC.", "",
        "| Standard differential topology input | Source and use | Status |",
        "| --- | --- | --- |",
        "| [Normal-line coordinates for an embedded surface circle](../ExoticS4/External/DiffTopSurfaceCircle.lean) | [Martelli, Proposition 4.7.5, p. 130](https://people.cs.dm.unipi.it/martelli/didattica/matematica/2026/Manifolds.pdf#page=138). Used with the proved tubular neighborhood theorem for X 1619–1624. | standard, to be discharged |",
        "| [Relative rounding of a four-corner curve](../ExoticS4/External/DiffTopCurveRounding.lean) "
        "| [Wall, §2.6, construction after Proposition 2.6.4](https://www.math.auckland.ac.nz/~hekmati/Books/Wall.pdf#page=70). "
        "Smooth regular arcs, local coordinate crosses, and four disjoint neighborhoods are caller data for X 1619–1624. "
        "| standard, to be discharged |",
        "",
        "**UNOWNED proof statements.** " + (", ".join(sorted(unowned)) or "None in this snapshot") + ".", "",
        f"{file_link(locations[HEADLINE], short(HEADLINE))} has the kernel leaves {kernel}. Its direct `sorryAx` sites are {direct}.",
        "The Section 3 hypotheses and standalone C3/C9 admissions below are candidate construction inputs. The admitted joint witness currently hides the construction of its fields from the proof term.", "",
        f"The inventory lists {count} field projections. Joint fields include all recursively reachable project records in the joint constructor’s type and field signatures. Paper route fields come from the named supporting models. Generic structures contribute fields to particular instances. Mathlib infrastructure is identified by the kernel leaves.", "",
        "TRL estimates are for the complete handoff described in the row. TRL 2 has a statement or proposed construction. TRL 3 has typed interfaces and local checks. TRL 4 has tested geometric or algebraic pieces. TRL 6 is proved or built at the stated scope. Owners are scoped from [PLAN.md](../PLAN.md), the [U17 handoff](spikes/U17.md) and the PR branches. Open PRs demonstrate work on the stated scope, sometimes only on a prerequisite. A closed PR or a note in PLAN alone does not establish current activity.", "",
        "Rows with multiple fields give the record name followed by each projection and its declaration line. † marks a named projection referenced by the elaborated headline through project declarations. Source line references in the paper column use X for *Exotic four-spheres detected by Khovanov homology* and F for *Gluing, sweep operators and skein width in dimension four*.", "",
        "| TRL | Lean declaration or field | Source | Paper lines | Owner | Worker currently on it | Status |",
        "| --- | --- | --- | --- | --- | --- | --- |",
    ]
    for row_values in sorted(rows):
        lines.append("| " + " | ".join(map(str, row_values)) + " |")
    external_sites = sorted(decl for decl in set().union(*sorries.values())
                            if decl.startswith(EXTERNAL))
    external_status = "The `ExoticS4.Characters.External` namespace has no remaining admitted declarations."
    if external_sites:
        external_status = ("The audit found these remaining external admissions: "
                           + ", ".join(f"`{short(decl)}`" for decl in external_sites) + ".")
    lines.extend([
        "",
        "## Interior blowups and curve collars",
        "",
        "| Lean declaration | Paper lines | Numbered reference | Status |",
        "| --- | --- | --- | --- |",
        "| [`exists_movingBlowupAtlas`](../ExoticS4/External/DiffTopBlowup.lean) | F 386–393, 397–398 | Melrose, [18.156 Lecture Notes, Proposition 11, pp. 22–23](https://math.mit.edu/~rbm/18.156Sp20/L156Sp20.pdf#page=22), on the disjoint graphs of the centres | standard, to be discharged |",
        "| [`isWeakHomotopyEquivalence_fixCurveCollar_of_nonempty`](../ExoticS4/External/DiffTopCurveCollar.lean) | F 319–324, 391–393 | Cerf, II §5, p. 331 Cor. 3 and p. 337 Prop. 9, applied to nonempty closed endpoint collars in [Kosanović–Teichner, Proposition 2.10 and §3](https://people.mpim-bonn.mpg.de/teichner/Math/ewExternalFiles/High-D.pdf#page=9) | standard, to be discharged |",
        "| [`continuous_ambientTangentProlongation`](../ExoticS4/External/DiffTopTangent.lean) | F 391–398 | Schmeding, Definition 2.1 and Remark 2.2, and [Glöckner, Lemmas 7.2–7.3](https://doi.org/10.4153/CJM-2017-048-5) for the restriction to diffeomorphisms in boundary charts | standard, to be discharged |",
        "",
        "## Section 3 external inputs",
        "",
        external_status + " The removed classification statements had no Lean proof callers.",
        "",
        "| Removed input | Paper caller | Lean replacement |",
        "| --- | --- | --- |",
        "| `External.dickson_SL2` | X 1546–1551, individual zone images | "
        "[Large-order specialization](../ExoticS4/Paper/Characters/PinProjectiveTests.lean) "
        "in [#925](https://github.com/kim-em/exotic-s4/pull/925) |",
        "| `External.aut_PSL2_sq_trace` | X 1552–1558, simultaneous word prescriptions | "
        "[Distinct odd test degrees](../ExoticS4/Paper/Characters/PinProjectiveTests.lean) "
        "give projective groups of different orders, and preserve constant square classes "
        "for the comparison at X 1595–1603. |",
        "",
        "The tractable next input on this route is the uniform curve lower count. "
        "`PinSliceHasseWeilLowerBound` is a hypothesis consumed by "
        "`card_pin_tests_of_trace_charts`, `card_pin_large_order_tests_of_trace_charts` and "
        "`card_pin_projective_tests_of_trace_charts`. The last feeds "
        "`exists_pin_projective_prescriptions`. The affine boundary comparison is proved. "
        "The split Galois cover, Frobenius counts on the twists and their assembly into the "
        "one-sided place estimate are the remaining arithmetic steps. "
        "[Affine lower-count handoff](../ExoticS4/Paper/Characters/PinAffineLowerBound.lean) · "
        "[Frobenius fiber work #972](https://github.com/kim-em/exotic-s4/pull/972)",
        "",
        "## Standard differential topology admissions",
        "",
        "These are textbook theorem statements with admitted proofs in [`ExoticS4.External.DiffTop`](../ExoticS4/External/DiffTop.lean).",
        "",
        "| Lean declaration | Paper lines | Numbered reference | Consumer | Status |",
        "| --- | --- | --- | --- | --- |",
    ])
    for decl, paper, reference, consumer in (
        ("`hasSupportedBallSections_interior`", "F 315–324, 385–398",
         "Cerf (1961), II §2.2.1, Théorème 5", "S3-04e/f positive exterior"),
        ("`hasSupportedLinearSections_interior`", "F 387–398",
         "Cerf (1961), II §3.4.3, Théorème 6′", "S3-04e/f direction-sphere model"),
        ("`isWeakHomotopyEquivalence_positiveInputJet`", "F 385–398",
         "Cerf (1961), II §5.1.5, Proposition 8 and corollary, and Lucas, Lemma 2.4", "S3-04d/f base comparison"),
        ("`exists_neatSurfaceCollars`", "F 589–598, 1294–1306",
         "Hirsch, Ch. 4 Theorem 6.2, and Kosinski, II (2.8.2)", "GM.2 slab collars and S3-09 sheet boundary"),
        ("`exists_neatSurfaceTube`", "F 589–598",
         "Hirsch, Ch. 4 Theorem 6.3", "GM.2 and S3-01 continued surface charts"),
        ("`exists_morseCriticalValueCrossings`", "F 587–601",
         "Cerf (1970), I §§3.1–3.2, and Wall, Theorem 4.6.1", "Scalar heights in S3-01d"),
    ):
        lines.append(f"| {decl} | {paper} | {reference} | {consumer} | standard, to be discharged |")
    lines.extend([
        "",
        "Regenerate with the [admission audit commands](../scripts/README.md#headline-admission-audit).",
        "",
        "## Standard surface capping",
        "",
        "| Declaration | Textbook statement | Paper caller | Status |",
        "| --- | --- | --- | --- |",
        "| [`ExoticS4.External.DiffTop.exists_cappedSurface_withPunctureBijection`](../ExoticS4/External/DiffTopSurfaceCapping.lean#L27) "
        "| J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Theorem 9.29 (attaching smooth manifolds along their boundaries), applied to one disk per boundary circle "
        "| F 1294–1306, Euler weights in Ren–Willis Prop. 2.8(5) | standard, to be discharged |",
        "",
    ])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inventory", type=Path)
    parser.add_argument("open_prs", type=Path)
    parser.add_argument("--revision", required=True)
    parser.add_argument("--date", required=True)
    args = parser.parse_args()
    open_prs = {pr["number"] for pr in json.loads(args.open_prs.read_text())}
    print(render(args.inventory.read_text(), open_prs, args.revision, args.date), end="")


if __name__ == "__main__":
    main()
