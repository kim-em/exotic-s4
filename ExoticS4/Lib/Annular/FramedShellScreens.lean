module

public import ExoticS4.Lib.Annular.FramedShellCorner

/-!
# Retained coordinate charts at nested shell corners

In a chart for F l.313–324, 382–398, give each vertex its own copy of the
ball (a *screen*). A site on a shell is measured in that copy, even when its
world radius is zero. Relative similarities act on positions and on the two
unit normals differently. Paths in a finite branching tree record which
similarities to apply to evaluate a site in any one of its ancestor screens.
See S3-04c for the collar, disjointness and chamber conditions.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.FramedShellScreens

open scoped ContDiff

/-- A finite substitution tree, with a chart at each vertex, a relative placement
at each input and a label at each remaining slot (F l.315–324, 358–359). -/
inductive Tree (I V L : Type*) where
  | slot (label : L)
  | node (chart : V) (arity : ℕ) (edge : Fin arity → I) (child : Fin arity → Tree I V L)

namespace Tree

variable {I V L M N : Type*}

/-- Insert one tree at each open slot, including nullary substitutions (F l.321–324). -/
def graft (T : Tree I V L) (U : L → Tree I V M) : Tree I V M :=
  match T with
  | .slot a => U a
  | .node v n e c => .node v n e fun i ↦ (c i).graft U

/-- Reassociation preserves all the intermediate charts, for any finite arities
and depths and before any condition on the scales (F l.321–324, 427–430). -/
theorem graft_assoc (T : Tree I V L) (U : L → Tree I V M) (W : M → Tree I V N) :
    (T.graft U).graft W = T.graft (fun a ↦ (U a).graft W) := by
  induction T <;> simp_all [graft]

/-- A path ending at a retained chart of type `V` or an open slot of type `L`
(F l.321–324). Evaluating from a subtree gives paths relative to its screen. -/
inductive Route : Tree I V L → List I → V ⊕ L → Prop where
  | slot (a : L) : Route (.slot a) [] (.inr a)
  | here (v : V) (n : ℕ) (e : Fin n → I) (c : Fin n → Tree I V L) :
      Route (.node v n e c) [] (.inl v)
  | down {v n e c p x} (i : Fin n) (rest : Route (c i) p x) :
      Route (.node v n e c) (e i :: p) x

/-- Every old vertex keeps its relative path on grafting (F l.321–324). -/
theorem Route.retain {T : Tree I V L} {p x} (h : Route T p x) (U : L → Tree I V M) :
    ∀ {v}, x = .inl v → Route (T.graft U) p (.inl v) := by
  induction h with
  | slot => intro v hv; cases hv
  | here => intro v hv; cases hv; exact .here ..
  | down i _ ih => exact fun hv ↦ .down i (ih hv)

/-- Evaluating an inserted site traverses exactly the two concatenated paths
(F l.321–324, 427–430). -/
theorem Route.insert {T : Tree I V L} {p x} (h : Route T p x) (U : L → Tree I V M)
    {a q y} (ha : x = .inr a) (k : Route (U a) q y) :
    Route (T.graft U) (p ++ q) y := by
  induction h with
  | slot => cases ha; exact k
  | here => cases ha
  | down i _ ih => exact .down i (ih ha)

end Tree

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A port in its parent's coordinates. Use oriented isometries in the geometric
application. The two unit normals transform by the isometry even at zero
scale (F l.386–390). -/
structure Port (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Center in the retaining vertex chart (F l.386–388). -/
  center : E
  /-- Isometric action on the direction sphere and port normals (F l.388–390). -/
  frame : E ≃ₗᵢ[ℝ] E
  /-- Nominal input radius before the relative shrink (F l.386–389). -/
  radius : ℝ

/-- Geometric conditions on the nominal ports in each screen. They only
compare siblings. A leaf or a nullary operation needs no ports (F l.315–317). -/
def Tree.Fits {V L : Type*} (port : I → Port E) : Tree I V L → Prop
  | .slot _ => True
  | .node _ _ edge child =>
    (∀ i, 0 < (port (edge i)).radius ∧
      (port (edge i)).radius + ‖(port (edge i)).center‖ < 1) ∧
    (∀ i j, i ≠ j → (port (edge i)).radius + (port (edge j)).radius <
      dist (port (edge i)).center (port (edge j)).center) ∧
    ∀ i, (child i).Fits port

/-- Every sibling separation and interior margin persists on grafting,
including inside vertices with zero incoming scale (F l.315–324, 397–398). -/
theorem Tree.Fits.graft {V L M : Type*} {port : I → Port E} (T : Tree I V L)
    (U : L → Tree I V M) (h : T.Fits port) (hU : ∀ a, (U a).Fits port) :
    (T.graft U).Fits port := by
  induction T with
  | slot a => exact hU a
  | node v n e c ih => exact ⟨h.1, h.2.1, fun i ↦ ih i (h.2.2 i)⟩

/-- One tree chart of the blown-up boundary. Each vertex carries its entire
parametrized coordinate, including distinct sites with the same world image.
The admissible geometric locus uses collared framed exteriors for these
coordinates (F l.315–324, 386–398). -/
structure Corner {V L : Type*} (T : Tree I V L) (Site : V → Type*)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Relative placements indexed by edge occurrence (F l.315–324). -/
  port : I → Port E
  /-- Sibling separation and containment in each parent (F l.315–317). -/
  fits : T.Fits port
  /-- Relative shrink factors including all simultaneous zero faces (F l.386–398). -/
  scale : I → Set.Icc (0 : ℝ) 1
  /-- The framed coordinates of every marked site in its own vertex (F l.382–389). -/
  localReading : (v : V) → Site v → E × E × E

/-- Insert a forest in the common labelled chart. The edge and vertex index
types can be disjoint unions over all the pieces. Each inserted tree uses
its own data at those indices (F l.321–324, 427–430). -/
def Corner.graft {V L M : Type*} {T : Tree I V L} {Site : V → Type*}
    (d : Corner T Site E) (U : L → Tree I V M) (hu : ∀ a, (U a).Fits d.port) :
    Corner (T.graft U) Site E :=
  { d with fits := d.fits.graft T U hu }

/-- The two associations agree as decorated trees, including every retained
coordinates and relative scale, with no nonvanishing hypothesis (F l.321–324). -/
theorem Corner.graft_assoc {V L M N : Type*} {T : Tree I V L} {Site : V → Type*}
    (d : Corner T Site E) (U : L → Tree I V M) (W : M → Tree I V N)
    (hu : ∀ a, (U a).Fits d.port) (hw : ∀ a, (W a).Fits d.port) :
    (⟨_, (d.graft U hu).graft W hw⟩ : Σ T' : Tree I V N, Corner T' Site E) =
      ⟨_, d.graft (fun a ↦ (U a).graft W) (fun a ↦ (hu a).graft _ _ hw)⟩ := by
  let pack (u : {T' : Tree I V N // T'.Fits d.port}) : Σ T' : Tree I V N, Corner T' Site E :=
    ⟨u.val, { d with fits := u.property }⟩
  let left : {T' : Tree I V N // T'.Fits d.port} :=
    ⟨_, ((d.graft U hu).graft W hw).fits⟩
  let right : {T' : Tree I V N // T'.Fits d.port} :=
    ⟨_, (d.graft (fun a ↦ (U a).graft W) (fun a ↦ (hu a).graft _ _ hw)).fits⟩
  exact congrArg pack (show left = right from Subtype.ext (T.graft_assoc U W))

/-- Placement of a marked point and its ordered normals in the parent screen.
The geometric corner cube has `0 ≤ t ≤ 1` (F l.382–390). -/
def Port.place (e : Port E) (t : ℝ) (z : E × E × E) : E × E × E :=
  (e.center + (t * e.radius) • e.frame z.1, e.frame z.2.1, e.frame z.2.2)

/-- The actual position and normals on a newly exposed radial product collar
agree after two consecutive shrinks, also at either zero endpoint
(F l.382–393). -/
theorem Port.radial_comp (e : Port E) (s t : ℝ) (z : E × E × E) :
    e.place s (t • z.1, z.2) = e.place (s * t) z := by
  simp [Port.place, smul_smul, mul_right_comm]

/-- The two product intervals cover the single exposed port interval, also
when one interval disappears (F l.382–393). The inner coordinate is retained
separately at zero incoming scale. -/
theorem collar_intervals {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    Set.Icc (s * t) s ∪ Set.Icc s 1 = Set.Icc (s * t) 1 := by
  exact Set.Icc_union_Icc_eq_Icc (mul_le_of_le_one_right hs.1 ht.2) hs.2

/-- Evaluate a marked framed site along a path from an ancestor screen, or from
world coordinates at the root (F l.382–390, 427–430). -/
def read (e : I → Port E) (t : I → ℝ) : List I → E × E × E → E × E × E
  | [], z => z
  | i :: p, z => (e i).place (t i) (read e t p z)

/-- The projection of a site from its own screen all the way to the root,
along its actual path in the finite tree (F l.386–390). -/
def Corner.project {V L : Type*} {T : Tree I V L} {Site : V → Type*}
    (d : Corner T Site E) {p v} (_path : T.Route p (.inl v)) (w : Site v) : E × E × E :=
  read d.port (fun i ↦ d.scale i) p (d.localReading v w)

/-- The two orders of evaluating a graft agree on every site, even when either
path contains several zero scales (F l.321–324, 427–435). -/
theorem read_append (e : I → Port E) (t : I → ℝ) (p q : List I) (z : E × E × E) :
    read e t (p ++ q) z = read e t p (read e t q z) := by
  induction p <;> simp_all [read]

/-- A marked vertex inserted at a genuine slot has the same projected framed
coordinates whether it is evaluated in its subtree or after grafting (F l.321–324,
427–430). -/
theorem Corner.project_graft {V L M : Type*} {T : Tree I V L} {Site : V → Type*}
    (d : Corner T Site E) (U : L → Tree I V M) (hu : ∀ a, (U a).Fits d.port)
    {p q a v} (h : T.Route p (.inr a)) (k : (U a).Route q (.inl v)) (w : Site v) :
    ((d.graft U hu).project (h.insert U rfl k) w) =
      read d.port (fun i ↦ d.scale i) p
        (read d.port (fun i ↦ d.scale i) q (d.localReading v w)) :=
  read_append ..

/-- Set all relative scales on a specified collapse stratum to zero (F l.386–398). -/
def face (J : Set I) (t : I → ℝ) (i : I) : ℝ :=
  open Classical in if i ∈ J then 0 else t i

/-- Restriction in either order amounts to setting the union of the zero
coordinates. All other scales and all vertex coordinates survive (F l.386–398). -/
theorem face_union (J H : Set I) (t : I → ℝ) : face J (face H t) = face (J ∪ H) t := by
  funext i; by_cases hj : i ∈ J <;> by_cases hh : i ∈ H <;> simp [face, hj, hh]

/-- The compact-family corner identity on the marked framed evaluation.
Here `p` can start at any retained vertex, including one already collapsed in
the world. Both the data and the local site can vary with the parameter (F l.386–398). -/
theorem read_face_overlap {K : Type*} (J H : Set I) (e : K → I → Port E)
    (t : K → I → ℝ) (p : List I) (z : K → E × E × E) :
    (fun k ↦ read (e k) (face J (face H (t k))) p (z k)) =
    (fun k ↦ read (e k) (face H (face J (t k))) p (z k)) := by
  simp only [face_union, Set.union_comm J H]

/-- Sewing two consecutive relative charts in the first chart's parent
(F l.321–324). A zero intermediate scale still has a separate screen. -/
def Port.join (e f : Port E) (s : ℝ) : Port E where
  center := e.center + (s * e.radius) • e.frame f.center
  radius := (s * e.radius) * f.radius
  frame := f.frame.trans e.frame

/-- The contracted chart and both successive charts give identical positions
and rotated normals on their overlap, including inside an already collapsed
ancestor (F l.321–324, 386–390). -/
theorem Port.place_join (e f : Port E) (s t : ℝ) (z : E × E × E) :
    (e.join f s).place t z = e.place s (f.place t z) := by
  simp [Port.place, Port.join, map_add, map_smul, smul_add, smul_smul, add_assoc,
    mul_left_comm, mul_comm]

/-- Joint continuity on arbitrary parameter spaces for a varying site. The
parameter can include the scale cube, a compact family and coordinates along
the tangle or its collars (F l.319–324, 382–398). -/
theorem continuous_read {K : Type*} [TopologicalSpace K] (e : K → I → Port E)
    (t : K → I → ℝ) (p : List I) (z : K → E × E × E)
    (hc : ∀ i, Continuous fun k ↦ (e k i).center)
    (hr : ∀ i, Continuous fun k ↦ (e k i).radius)
    (hf : ∀ i, Continuous fun u : K × E ↦ (e u.1 i).frame u.2)
    (ht : ∀ i, Continuous fun k ↦ t k i) (hz : Continuous z) :
    Continuous fun k ↦ read (e k) (t k) p (z k) := by
  induction p with
  | nil => exact hz
  | cons i p ih =>
    exact ((hc i).add (((ht i).mul (hr i)).smul ((hf i).comp (continuous_id.prodMk ih.fst)))).prodMk
      (((hf i).comp (continuous_id.prodMk ih.snd.fst)).prodMk
        ((hf i).comp (continuous_id.prodMk ih.snd.snd)))

/-- Joint smoothness for smooth singular families of screen evaluations. In
particular this applies on every closed face by smooth ambient extension
of the relative scale coordinates (F l.319–324, 382–398). -/
theorem contDiff_read {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (e : K → I → Port E) (t : K → I → ℝ) (p : List I) (z : K → E × E × E)
    (hc : ∀ i, ContDiff ℝ ∞ fun k ↦ (e k i).center)
    (hr : ∀ i, ContDiff ℝ ∞ fun k ↦ (e k i).radius)
    (hf : ∀ i, ContDiff ℝ ∞ fun u : K × E ↦ (e u.1 i).frame u.2)
    (ht : ∀ i, ContDiff ℝ ∞ fun k ↦ t k i) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ fun k ↦ read (e k) (t k) p (z k) := by
  induction p with
  | nil => exact hz
  | cons i p ih =>
    exact ((hc i).add (((ht i).mul (hr i)).smul ((hf i).comp (contDiff_id.prodMk ih.fst)))).prodMk
      (((hf i).comp (contDiff_id.prodMk ih.snd.fst)).prodMk
        ((hf i).comp (contDiff_id.prodMk ih.snd.snd)))

/-- Every marked point of a scaled input is still within its original radius.
The bound is in its parent screen even when that screen has zero world radius
(F l.386–398, 427–430). -/
theorem Port.dist_place_le (e : Port E) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hr : 0 ≤ e.radius) (z : E × E × E) (hz : ‖z.1‖ ≤ 1) :
    dist (e.place t z).1 e.center ≤ e.radius := by
  simpa [Port.place, dist_eq_norm, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ht.1, abs_of_nonneg hr] using
    (mul_le_mul_of_nonneg_left hz (mul_nonneg ht.1 hr)).trans
      (by simpa using mul_le_mul_of_nonneg_right ht.2 hr : (t * e.radius) * 1 ≤ e.radius)

/-- A nested site stays inside the unit ball of its ancestor for every choice
of zero scales (F l.397–398). -/
theorem read_norm_le (e : I → Port E) (t : I → ℝ) (p : List I) (z : E × E × E)
    (ht : ∀ i, t i ∈ Set.Icc 0 1) (hr : ∀ i, 0 ≤ (e i).radius)
    (hb : ∀ i, (e i).radius + ‖(e i).center‖ ≤ 1) (hz : ‖z.1‖ ≤ 1) :
    ‖(read e t p z).1‖ ≤ 1 := by
  induction p with
  | nil => exact hz
  | cons i p ih =>
    let y := (e i).place (t i) (read e t p z)
    calc
      ‖y.1‖ ≤ ‖(e i).center‖ + ‖y.1 - (e i).center‖ := norm_le_insert' ..
      _ ≤ ‖(e i).center‖ + (e i).radius := add_le_add_right
        (by simpa [dist_eq_norm] using (e i).dist_place_le (ht i) (hr i) _ ih) _
      _ ≤ 1 := by simpa [add_comm] using hb i

/-- After the first chamber input, any number of substitutions, including
collapsed branches, stay in that chamber (F l.397–398, 427–435). -/
theorem read_mem_chamber (root : Port E) {C : Set E}
    (hc : Metric.closedBall root.center root.radius ⊆ C) {s : ℝ}
    (hs : s ∈ Set.Icc 0 1) (hroot : 0 ≤ root.radius)
    (e : I → Port E) (t : I → ℝ) (p : List I) (z : E × E × E)
    (ht : ∀ i, t i ∈ Set.Icc 0 1) (hr : ∀ i, 0 ≤ (e i).radius)
    (hb : ∀ i, (e i).radius + ‖(e i).center‖ ≤ 1) (hz : ‖z.1‖ ≤ 1) :
    (root.place s (read e t p z)).1 ∈ C :=
  hc (root.dist_place_le hs hroot _ (read_norm_le e t p z ht hr hb hz))

/-- Descendants attached at distinct, strictly separated sibling ports remain
distinct in that screen, even when the world locations coincide (F l.386–398). -/
theorem Port.separate (e f : Port E) (h : e.radius + f.radius < dist e.center f.center)
    {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (he : 0 ≤ e.radius) (hf : 0 ≤ f.radius) {z w : E × E × E}
    (hz : ‖z.1‖ ≤ 1) (hw : ‖w.1‖ ≤ 1) :
    (e.place s z).1 ≠ (f.place t w).1 := by
  intro eq
  exact h.not_ge ((dist_triangle e.center (e.place s z).1 f.center).trans
    (add_le_add (by simpa [dist_comm] using e.dist_place_le hs he z hz)
      (eq ▸ f.dist_place_le ht hf w hw)))

/-- Closed face where every edge in `J` collapses. Further zero coordinates
are allowed (F l.386–398). -/
def stratum (J : Set I) : Set (I → ℝ) :=
  {t | (∀ i, t i ∈ Set.Icc 0 1) ∧ ∀ i ∈ J, t i = 0}

/-- On a common chart, two continuous extensions from the relative positive
part agree at every deeper corner. The target may itself be a Hausdorff
space of family evaluations (F l.319–324, 386–398). -/
theorem eqOn_stratum_of_positive {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (J : Set I) {F G : (I → ℝ) → Y} (hF : ContinuousOn F (stratum J))
    (hG : ContinuousOn G (stratum J))
    (h : ∀ t ∈ stratum J, (∀ i ∉ J, 0 < t i) → F t = G t) : Set.EqOn F G (stratum J) := by
  classical
  intro t ht
  let path (s : ℝ) := face J (fun i ↦ (1 - s) * t i + s)
  have hc : Continuous path := continuous_pi fun i ↦ by
    by_cases hi : i ∈ J <;> simp [path, face, hi] <;> fun_prop
  have hm : Set.MapsTo path (Set.Icc 0 1) (stratum J) := fun s hs ↦
    ⟨fun i ↦ by
      by_cases hi : i ∈ J
      · simp [path, face, hi]
      · simp only [path, face, ite_eq_right hi, Set.mem_Icc]
        exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (ht.1 i).1) hs.1,
          by nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr (ht.1 i).2)]⟩,
     fun i hi ↦ by simp [path, face, hi]⟩
  have he : Set.EqOn (F ∘ path) (G ∘ path) (Set.Ioc 0 1) := fun s hs ↦
    h _ (hm ⟨hs.1.le, hs.2⟩) fun i hi ↦ by
      simpa [path, face, hi] using add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr hs.2) (ht.1 i).1) hs.1
  have hp : path 0 = t := funext fun i ↦ by
    by_cases hi : i ∈ J <;> simp [path, face, hi, ht.2]
  simpa only [Function.comp_apply, hp] using he.of_subset_closure
    (hF.comp hc.continuousOn hm) (hG.comp hc.continuousOn hm) Set.Ioc_subset_Icc_self
    (by rw [closure_Ioc zero_ne_one]) (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩)

section

variable {K : Type*} [TopologicalSpace K] (J : Set I)

local notation "familyFace" => (Set.prod (Set.univ : Set K) (stratum J))

/-- For a family of framed sites and moving ports over a closed face, its path
evaluation is the unique continuous extension of its relatively positive evaluation.
The family parameter may include a marked strand coordinate; no compactness
restriction is needed on an individual chart (F l.319–324, 386–398). -/
theorem unique_read_extension (p : List I)
    (e : K × (I → ℝ) → I → Port E) (z G : K × (I → ℝ) → E × E × E)
    (hc : ∀ i, ContinuousOn (fun x ↦ (e x i).center) familyFace)
    (hr : ∀ i, ContinuousOn (fun x ↦ (e x i).radius) familyFace)
    (hf : ∀ i, Continuous (fun u : familyFace × E ↦ (e u.1.val i).frame u.2))
    (hz : ContinuousOn z familyFace) (hG : ContinuousOn G familyFace)
    (h : ∀ k t, t ∈ stratum J → (∀ i ∉ J, 0 < t i) →
      G (k, t) = read (e (k, t)) t p (z (k, t))) :
    Set.EqOn G (fun x ↦ read (e x) x.2 p (z x)) familyFace := by
  have hR : ContinuousOn (fun x ↦ read (e x) x.2 p (z x)) familyFace :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_read (fun x : familyFace ↦ e x.val)
      (fun x i ↦ x.val.2 i) p (fun x ↦ z x.val)
      (fun i ↦ (hc i).domRestrict) (fun i ↦ (hr i).domRestrict) hf
      (fun i ↦ (continuous_apply i).comp (continuous_snd.comp continuous_subtypeVal)) hz.domRestrict)
  intro x hx
  have hm : Set.MapsTo (fun t ↦ (x.1, t)) (stratum J) familyFace := fun _ ht ↦ ⟨Set.mem_univ _, ht⟩
  exact eqOn_stratum_of_positive J (hG.comp (continuous_const.prodMk continuous_id).continuousOn hm)
    (hR.comp (continuous_const.prodMk continuous_id).continuousOn hm) (h x.1) hx.2

end

open FramedShellTree

/-- Evaluate the #841 graft in the retained input screen of its first shell.
Only the nominal port radius occurs in a denominator. The moving placement
is `w ↦ A.center + s * A.radius * w` (F l.386–398). -/
def enter (A B : Shell) (s : ℝ) : Shell where
  center := B.center
  radius := B.radius
  height w := A.height (A.center + s * A.radius * w) / A.radius + B.height w
  angle w := s * A.angle (A.center + s * A.radius * w) + B.angle w

/-- The inner screen of a three-level evaluation extends smoothly through both
zero factors for varying profiles, ports and observation sites. In particular
both ordered normals extend (F l.382–398). -/
theorem enter_framed_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (A B : P → Shell) (s t : P → ℝ) (p : P × ℝ)
    (hs : ContDiff ℝ ∞ s) (ht : ContDiff ℝ ∞ t)
    (hc : ContDiff ℝ ∞ fun k ↦ (A k).center) (hb : ContDiff ℝ ∞ fun k ↦ (A k).radius)
    (hn : (A p.1).radius ≠ 0)
    (hA : ContDiff ℝ ∞ fun u : P × ℝ ↦ (A u.1).height u.2)
    (hB : ContDiff ℝ ∞ fun u : P × ℝ ↦ (B u.1).height u.2)
    (kA : ContDiff ℝ ∞ fun u : P × ℝ ↦ (A u.1).angle u.2)
    (kB : ContDiff ℝ ∞ fun u : P × ℝ ↦ (B u.1).angle u.2) :
    ContDiffAt ℝ ∞ (fun u : P × ℝ ↦
      ((enter (A u.1) (B u.1) (s u.1)).shrink (t u.1)).framedPoint u.2) p := by
  have hu : ContDiff ℝ ∞ (fun z : P × ℝ ↦
      (z.1, (A z.1).center + s z.1 * (A z.1).radius * z.2)) :=
    contDiff_fst.prodMk ((hc.comp contDiff_fst).add
      ((((hs.mul hb).comp contDiff_fst).mul contDiff_snd)))
  exact Shell.rescaled_framedPoint_contDiffAt (fun k ↦ enter (A k) (B k) (s k)) t p ht.contDiffAt
    (((hA.comp hu).contDiffAt.div (hb.comp contDiff_fst).contDiffAt hn).add hB.contDiffAt)
    (((hs.comp contDiff_fst).mul (kA.comp hu)).contDiffAt.add kB.contDiffAt)

/-- At a positive relative scale, the height and angle are those of the
actual shrink-graft-shrink, in inner coordinates (F l.386–398). -/
theorem enter_positive (A B : Shell) {s : ℝ} (hs : s ≠ 0) (hb : A.radius ≠ 0)
    (t w : ℝ) :
    let x := A.center + s * A.radius * w
    let outer := Shell.two A B s t
    let inner := (enter A B s).shrink t
    outer.height x = (s * A.radius) * inner.height w ∧ outer.angle x = inner.angle w := by
  have hcoord : (A.center + s * A.radius * w - A.center) / (s * A.radius) = w := by
    field_simp; ring
  simp only [Shell.two, Shell.shrink, Shell.graft, enter, hcoord]
  constructor
  · field_simp
  · simp

/-- On the common locus the ordered framed normals of #841 agree with the
inner screen. The calculation includes the derivative of the outer graph
at the moving site (F l.382–398). -/
theorem enter_normals (A B : Shell) {s : ℝ} (hs : s ≠ 0) (hb : A.radius ≠ 0)
    (t w : ℝ) (hA : Differentiable ℝ A.height) (hB : Differentiable ℝ B.height) :
    ((Shell.two A B s t).framedPoint (A.center + s * A.radius * w)).2 =
      (((enter A B s).shrink t).framedPoint w).2 := by
  let a := A.center
  let b := s * A.radius
  let outer := Shell.two A B s t
  let inner := (enter A B s).shrink t
  have hb' : b ≠ 0 := mul_ne_zero hs hb
  have houter : Differentiable ℝ outer.height := by dsimp [outer, Shell.two, Shell.shrink, Shell.graft]; fun_prop
  have hinner : Differentiable ℝ inner.height := by dsimp [inner, enter, Shell.shrink]; fun_prop
  have hi : HasDerivAt (fun u : ℝ ↦ a + b * u) b w := by
    simpa using (((hasDerivAt_id' w).const_mul b).const_add a)
  have eq : (outer.height ∘ (fun u ↦ a + b * u)) = (fun u ↦ b * inner.height u) :=
    funext fun u ↦ (enter_positive A B hs hb t u).1
  have d := ((houter _).hasDerivAt.comp w hi).deriv
  rw [eq, ((hinner w).hasDerivAt.const_mul b).deriv] at d
  have dm : deriv outer.height (a + b * w) = deriv inner.height w := by
    exact mul_right_cancel₀ hb' ((mul_comm ..).trans d).symm
  dsimp [outer, inner, a, b] at dm
  simp only [Shell.framedPoint, dm, (enter_positive A B hs hb t w).2]

/-- The middle-unit face sews the next shell either before or after entering
the incoming screen. This equality keeps its moving graph and angle even at
zero incoming scale (F l.321–324, 434–435). -/
theorem enter_graft (A B C : Shell) (s : ℝ) :
    (enter A B s).graft C = enter A (B.graft C) s := by
  ext w <;> simp [Shell.graft, enter, add_assoc]

/-- Positive incoming placement may be flattened before entering the next
child or the incoming screen may be retained. The resulting innermost graph
and angle agree for every next scale, even zero (F l.321–324, 386–398). -/
theorem enter_enter (A B C : Shell) {r : ℝ} (hr : r ≠ 0) (ha : A.radius ≠ 0)
    (s : ℝ) :
    enter ((A.shrink r).graft B) C s = enter (enter A B r) C s := by
  let w (u : ℝ) := B.center + s * B.radius * u
  have coord (u : ℝ) :
      ((A.shrink r).graft B).center + s * ((A.shrink r).graft B).radius * u =
      A.center + r * A.radius * w u := by dsimp [Shell.shrink, Shell.graft, w]; ring
  have hh (u : ℝ) := (enter_positive A B hr ha 1 (w u)).1
  have hk (u : ℝ) := (enter_positive A B hr ha 1 (w u)).2
  simp only [Shell.two, Shell.shrink_one] at hh hk
  ext u
  · rfl
  · rfl
  · change _ / _ + _ = _ / _ + _
    rw [coord, hh]
    simp [enter, Shell.graft, Shell.shrink, w, field]
  · change _ * _ + _ = _ * _ + _
    rw [coord, hk]
    rfl

/-- On the middle-unit face both evaluations give the same ordered normals
in both screen coordinates, including a zero incoming and terminal scale
(F l.321–324, 386–398, 434–435). -/
theorem enter_middle_normals (A B C : Shell) (r t w : ℝ) (hb : B.radius ≠ 0)
    (hA : Differentiable ℝ A.height) (hB : Differentiable ℝ B.height)
    (hC : Differentiable ℝ C.height) :
    (((enter A (B.graft C) r).shrink t).framedPoint (B.center + B.radius * w)).2 =
      (((enter (enter A B r) C 1).shrink t).framedPoint w).2 := by
  have hd : Differentiable ℝ (enter A B r).height := by dsimp [enter]; fun_prop
  rw [← enter_graft]
  simpa only [Shell.two, Shell.shrink_one, one_mul, enter] using
    enter_normals (enter A B r) C one_ne_zero hb t w hd hC

/-- Strict matching of two chamber evaluations at a fixed cut configuration
(F l.321–322, 427–430). -/
abbrev Match {A B C : Type*} (l : A → C) (r : B → C) :=
  {p : A × B // l p.1 = r p.2}

/-- Local chamber gluing with arbitrary fibers of screen decorations. Decorating
a matching pair in its two chambers is homeomorphic to matching the decorated
chambers over the original boundary face. A path in the face may be included in the
left factor to use the path-space homotopy pullback (F l.427–438). -/
def chamberHomeomorph {A B C U V : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace U] [TopologicalSpace V] (l : A → C) (r : B → C)
    (u : U → A) (v : V → B) (hu : Continuous u) (hv : Continuous v) :
    {q : Match l r × (U × V) // q.1.val = (u q.2.1, v q.2.2)} ≃ₜ
      Match (l ∘ u) (r ∘ v) where
  toFun q := ⟨q.val.2, show l (u q.val.2.1, v q.val.2.2).1 = r (u q.val.2.1, v q.val.2.2).2 from
    q.property ▸ q.val.1.property⟩
  invFun q := ⟨(⟨(u q.val.1, v q.val.2), q.property⟩, q.val), rfl⟩
  left_inv q := Subtype.ext (Prod.ext (Subtype.ext q.property.symm) rfl)
  right_inv _ := rfl
  continuous_toFun := (continuous_snd.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    ((((hu.comp (continuous_fst.comp continuous_subtypeVal)).prodMk
      (hv.comp (continuous_snd.comp continuous_subtypeVal))).subtype_mk _).prodMk
        continuous_subtypeVal).subtype_mk _

end ExoticS4.Annular.FramedShellScreens
