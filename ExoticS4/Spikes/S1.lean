import ExoticS4.Paper.PlanarHom.TrackOrder

/-!
# Risk Spike S1: Repairing the Track-Order Hypothesis (`Spine.Planar.parallel`)

This module records the Lean verification for risk spike S1 (risk register item R01, PLAN node
`III.2e`, paper X lines 4017–4033 and 4059–4067):

1. **Defect diagnosis (`unguardedParallel_forces_orderPreserving`).** In the original unguarded
   statement of `Spine.Planar.parallel` (without `x ≠ y` and `x' ≠ y'`), specializing `x' = x` and
   `y' = x` collapses the right-hand comparison to `False ↔ False` and proves
   `pos x < pos y ↔ pos (S.ι x) < pos (S.ι y)` for *every* same-level parallel pair.
2. **Geometric obstruction (`astraDisk`, `no_port_directions_orderPreserving`).** On the explicit
   12-point vertex disk with cyclic boundary points `0–11`, ports `0–3`, `4–7`, `8–11`, and chords
   `(2,5), (3,4), (6,9), (7,8), (10,1), (11,0)`, the chords form a crossingless matching
   (`Matching 12`), each parallel bundle `(p, q)` preserves `pos` iff the two port orientations are
   opposite (`d p ≠ d q`), and **zero** of the eight port-direction choices `d : Fin 3 → Bool` make
   all three parallel bundles order-preserving (parity around a triangle).
3. **Equivalence of repairs (`parallel_iff_exists_transportSign`).** Adding `x ≠ y → x' ≠ y'` to
   `parallel` is logically equivalent, under the edge-order axioms of `Spine.Planar`, to supplying a
   port-pair transport sign `rev : E × Bool → E × Bool → Bool`.
4. **Full two-level pair-of-pants verification (`astraThetaSpine`, `astraThetaPlanar`,
   `astraTheta_same_order`, `astraTheta_nonInterleaving_track`).** Realizing `astraDisk` and its
   surface-oriented mirror on both levels of a two-vertex, three-edge pair-of-pants theta spine
   satisfies `Spine.DiskPlanar` and `Spine.Planar` for *all eight* choices of edge transverse
   directions `d : Fin 3 → Bool`, recovering `same_order`, `nonInterleaving_track`, and
   `astraThetaTrackwiseEquiv`.
-/

namespace ExoticS4.Spikes.S1

open ExoticS4.PlanarHom

/-! ### 1. The unguarded quantifier defect -/

/-- The original unguarded `parallel` quantifier (omitting `x ≠ y` and `x' ≠ y'`). -/
def UnguardedParallel {E : Type*} (S : Spine E) (level : S.PFoot → Bool)
    (pos : S.PFoot → ℕ) : Prop :=
  ∀ x y x' y' : S.PFoot, x.1 = y.1 → x'.1 = x.1 → y'.1 = x.1 →
    level x = level y → level x' = level y' → (S.ι x).1 = (S.ι y).1 →
    (S.ι x').1 = (S.ι x).1 → (S.ι y').1 = (S.ι x).1 →
    ((pos x < pos y ↔ pos (S.ι x) < pos (S.ι y)) ↔
      (pos x' < pos y' ↔ pos (S.ι x') < pos (S.ι y')))

/-- Specializing `UnguardedParallel` at `x' = x` and `y' = x` collapses the right-hand comparison
to `False ↔ False` and forces order preservation for every same-level parallel pair. -/
theorem unguardedParallel_forces_orderPreserving {E : Type*} {S : Spine E}
    {level : S.PFoot → Bool} {pos : S.PFoot → ℕ}
    (hpar : UnguardedParallel S level pos) {x y : S.PFoot}
    (hp : x.1 = y.1) (hl : level x = level y) (hQ : (S.ι x).1 = (S.ι y).1) :
    pos x < pos y ↔ pos (S.ι x) < pos (S.ι y) := by
  have h := hpar x y x x hp rfl rfl hl rfl hQ rfl rfl
  simpa using h

/-! ### 2. Equivalence of distinctness-guarded `parallel` and port-pair transport signs -/

/-- The repaired `parallel` quantifier with distinctness guards on both compared pairs. -/
def GuardedParallel {E : Type*} (S : Spine E) (level : S.PFoot → Bool)
    (pos : S.PFoot → ℕ) : Prop :=
  ∀ x y x' y' : S.PFoot, x ≠ y → x' ≠ y' →
    x.1 = y.1 → x'.1 = x.1 → y'.1 = x.1 →
    level x = level y → level x' = level y' → (S.ι x).1 = (S.ι y).1 →
    (S.ι x').1 = (S.ι x).1 → (S.ι y').1 = (S.ι x).1 →
    ((pos x < pos y ↔ pos (S.ι x) < pos (S.ι y)) ↔
      (pos x' < pos y' ↔ pos (S.ι x') < pos (S.ι y')))

/-- Under level preservation by `ι` and distinctness of `pos` on same-port same-level feet,
`GuardedParallel` is equivalent to the existence of a port-pair transport sign `rev`. -/
theorem parallel_iff_exists_transportSign {E : Type*} (S : Spine E)
    (level : S.PFoot → Bool) (pos : S.PFoot → ℕ)
    (hl_ι : ∀ x, level (S.ι x) = level x)
    (hpos_ne : ∀ x y : S.PFoot, x ≠ y → x.1 = y.1 → level x = level y → pos x ≠ pos y) :
    GuardedParallel S level pos ↔
      ∃ rev : E × Bool → E × Bool → Bool,
        ∀ x y : S.PFoot, x.1 = y.1 → level x = level y → (S.ι x).1 = (S.ι y).1 →
          (pos x < pos y ↔
            if rev x.1 (S.ι x).1 then pos (S.ι y) < pos (S.ι x)
            else pos (S.ι x) < pos (S.ι y)) := by
  constructor
  · intro hpar
    classical
    refine ⟨fun P Q ↦ decide (∃ x₀ y₀ : S.PFoot, x₀ ≠ y₀ ∧ x₀.1 = P ∧ y₀.1 = P ∧
      level x₀ = level y₀ ∧ (S.ι x₀).1 = Q ∧ (S.ι y₀).1 = Q ∧
      ¬ (pos x₀ < pos y₀ ↔ pos (S.ι x₀) < pos (S.ι y₀))), ?_⟩
    intro x y hp hl hQ
    by_cases hxy : x = y
    · subst hxy
      split_ifs <;> simp
    · have hιxy : S.ι x ≠ S.ι y := fun h ↦ hxy (by rw [← S.ι_ι x, h, S.ι_ι])
      have hposι : pos (S.ι x) ≠ pos (S.ι y) :=
        hpos_ne (S.ι x) (S.ι y) hιxy hQ ((hl_ι x).trans (hl.trans (hl_ι y).symm))
      split_ifs with hrev
      · obtain ⟨x₀, y₀, hx₀y₀, hx₀P, hy₀P, hl₀, hιx₀Q, hιy₀Q, hnot⟩ := of_decide_eq_true hrev
        have par := hpar x y x₀ y₀ hxy hx₀y₀ hp hx₀P hy₀P hl hl₀ hQ hιx₀Q hιy₀Q
        have hnot' : ¬ (pos x < pos y ↔ pos (S.ι x) < pos (S.ι y)) := fun h ↦ hnot (par.1 h)
        have hlt_iff : pos (S.ι y) < pos (S.ι x) ↔ ¬ pos (S.ι x) < pos (S.ι y) := by omega
        tauto
      · simp only [decide_eq_true_eq, not_exists, not_and, Classical.not_not] at hrev
        exact hrev x y hxy rfl hp.symm hl rfl hQ.symm
  · rintro ⟨rev, hrev⟩ x y x' y' hxne hx'ne hp hx' hy' hl hl' hQ hιx hιy
    have hιxy : S.ι x ≠ S.ι y := fun h ↦ hxne (by rw [← S.ι_ι x, h, S.ι_ι])
    have hιx'y' : S.ι x' ≠ S.ι y' := fun h ↦ hx'ne (by rw [← S.ι_ι x', h, S.ι_ι])
    have hposι : pos (S.ι x) ≠ pos (S.ι y) :=
      hpos_ne (S.ι x) (S.ι y) hιxy hQ ((hl_ι x).trans (hl.trans (hl_ι y).symm))
    have hposι' : pos (S.ι x') ≠ pos (S.ι y') :=
      hpos_ne (S.ι x') (S.ι y') hιx'y' (hιx.trans hιy.symm)
        ((hl_ι x').trans (hl'.trans (hl_ι y').symm))
    rw [hrev x y hp hl hQ, hrev x' y' (hx'.trans hy'.symm) hl' (hιx.trans hιy.symm), hx', hιx]
    split_ifs <;> omega

/-! ### 3. The explicit 12-point three-port vertex disk test -/

/-- Partner lookup table on `Fin 12` for the 12-point vertex disk:
`(2,5), (3,4), (6,9), (7,8), (10,1), (11,0)`. -/
def astraFun : Fin 12 → Fin 12
  | 0 => 11
  | 1 => 10
  | 2 => 5
  | 3 => 4
  | 4 => 3
  | 5 => 2
  | 6 => 9
  | 7 => 8
  | 8 => 7
  | 9 => 6
  | 10 => 1
  | 11 => 0

/-- The six chords `(2,5), (3,4), (6,9), (7,8), (10,1), (11,0)` form a crossingless matching of
the 12 cyclically ordered boundary points. -/
def astraDisk : Matching 12 where
  toFun := astraFun
  invol' := by decide
  ne' := by decide
  nest' := by decide

/-- Port index `0, 1, 2` of a boundary point on the 12-point disk (`0–3`, `4–7`, `8–11`). -/
def portOf12 (p : Fin 12) : Fin 3 := ⟨p.val / 4, by omega⟩

theorem astraDisk_port_ne : ∀ q : Fin 12, portOf12 (astraDisk q) ≠ portOf12 q := by decide

/-- Transverse position in `0..3` of a boundary point on its port under port directions `d`. -/
def pos12 (d : Fin 3 → Bool) (p : Fin 12) : ℕ :=
  if d (portOf12 p) then 3 - p.val % 4 else p.val % 4

theorem pos12_lt (d : Fin 3 → Bool) (p : Fin 12) : pos12 d p < 4 := by
  simp only [pos12]
  split_ifs <;> omega

/-- Whether a parallel pair `(p, q)` on the 12-point disk preserves `pos12 d`. -/
def PairOrderPreserving (d : Fin 3 → Bool) (p q : Fin 12) : Prop :=
  pos12 d p < pos12 d q ↔ pos12 d (astraDisk p) < pos12 d (astraDisk q)

/-- Whether all parallel pairs on the 12-point disk preserve `pos12 d`. -/
def AllBundlesOrderPreserving (d : Fin 3 → Bool) : Prop :=
  ∀ p q : Fin 12, portOf12 p = portOf12 q →
    portOf12 (astraDisk p) = portOf12 (astraDisk q) →
    PairOrderPreserving d p q

/-- The `(0, 1)` bundle `{(2,5), (3,4)}` is order-preserving iff ports `0` and `1` have opposite
orientations. -/
theorem bundle01_orderPreserving_iff (d : Fin 3 → Bool) :
    PairOrderPreserving d 2 3 ↔ d 0 ≠ d 1 := by
  cases h0 : d 0 <;> cases h1 : d 1 <;>
    simp [PairOrderPreserving, pos12, portOf12, astraDisk, astraFun, h0, h1]

/-- The `(1, 2)` bundle `{(6,9), (7,8)}` is order-preserving iff ports `1` and `2` have opposite
orientations. -/
theorem bundle12_orderPreserving_iff (d : Fin 3 → Bool) :
    PairOrderPreserving d 6 7 ↔ d 1 ≠ d 2 := by
  cases h1 : d 1 <;> cases h2 : d 2 <;>
    simp [PairOrderPreserving, pos12, portOf12, astraDisk, astraFun, h1, h2]

/-- The `(2, 0)` bundle `{(10,1), (11,0)}` is order-preserving iff ports `2` and `0` have opposite
orientations. -/
theorem bundle20_orderPreserving_iff (d : Fin 3 → Bool) :
    PairOrderPreserving d 10 11 ↔ d 2 ≠ d 0 := by
  cases h2 : d 2 <;> cases h0 : d 0 <;>
    simp [PairOrderPreserving, pos12, portOf12, astraDisk, astraFun, h2, h0]

/-- Zero of the eight choices of port directions `d : Fin 3 → Bool` make all three parallel bundles
of `astraDisk` order-preserving: adjacent ports around a triangle cannot all be oppositely
oriented. -/
theorem no_port_directions_orderPreserving :
    ¬ ∃ d : Fin 3 → Bool, AllBundlesOrderPreserving d := by
  rintro ⟨d, hd⟩
  have h01 : d 0 ≠ d 1 := (bundle01_orderPreserving_iff d).1 (hd 2 3 (by decide) (by decide))
  have h12 : d 1 ≠ d 2 := (bundle12_orderPreserving_iff d).1 (hd 6 7 (by decide) (by decide))
  have h20 : d 2 ≠ d 0 := (bundle20_orderPreserving_iff d).1 (hd 10 11 (by decide) (by decide))
  cases hd0 : d 0 <;> cases hd1 : d 1 <;> cases hd2 : d 2 <;> simp_all

/-! ### 4. Two-level pair-of-pants theta spine satisfying the repaired hypothesis -/

/-- Level of a bent-boundary foot on an 8-foot edge (`0..3` on level `false`, `4..7` on `true`). -/
def footLevel (i : Fin 8) : Bool := decide (4 ≤ i.val)

/-- Transverse position `0..3` across an 8-foot edge (reversed on the second half `4..7`). -/
def footPos (i : Fin 8) : ℕ := if i.val < 4 then i.val else 7 - i.val

theorem footPos_lt (i : Fin 8) : footPos i < 4 := by
  simp only [footPos]
  split_ifs <;> omega

/-- Reconstruct the bent-boundary foot index on an 8-foot edge from its level and `pos < 4`. -/
def mkFoot (lv : Bool) (p : ℕ) (hp : p < 4) : Fin 8 :=
  ⟨if lv then 7 - p else p, by split_ifs <;> omega⟩

@[simp]
theorem footLevel_mkFoot (lv : Bool) (p : ℕ) (hp : p < 4) :
    footLevel (mkFoot lv p hp) = lv := by
  cases lv <;> simp [footLevel, mkFoot] <;> omega

@[simp]
theorem footPos_mkFoot (lv : Bool) (p : ℕ) (hp : p < 4) :
    footPos (mkFoot lv p hp) = p := by
  cases lv <;> simp only [footPos, mkFoot, ↓reduceIte, Bool.false_eq_true] <;>
    split_ifs <;> omega

@[simp]
theorem mkFoot_footLevel_footPos (i : Fin 8) (hp : footPos i < 4) :
    mkFoot (footLevel i) (footPos i) hp = i := by
  ext
  have := i.isLt
  simp only [mkFoot, footLevel, footPos, decide_eq_true_eq]
  split_ifs <;> omega

/-- Encode `(edge, pos)` as a point on the 12-point vertex disk according to edge direction `d`. -/
def toDisk12 (d : Fin 3 → Bool) (e : Fin 3) (p : ℕ) (hp : p < 4) : Fin 12 :=
  ⟨4 * e.val + (if d e then 3 - p else p), by split_ifs <;> omega⟩

@[simp]
theorem portOf12_toDisk12 (d : Fin 3 → Bool) (e : Fin 3) (p : ℕ) (hp : p < 4) :
    portOf12 (toDisk12 d e p hp) = e := by
  ext
  simp only [portOf12, toDisk12]
  split_ifs <;> omega

@[simp]
theorem pos12_toDisk12 (d : Fin 3 → Bool) (e : Fin 3) (p : ℕ) (hp : p < 4) :
    pos12 d (toDisk12 d e p hp) = p := by
  rw [pos12, portOf12_toDisk12]
  simp only [toDisk12]
  cases d e <;> simp <;> omega

@[simp]
theorem toDisk12_portOf12_pos12 (d : Fin 3 → Bool) (q : Fin 12) (hp : pos12 d q < 4) :
    toDisk12 d (portOf12 q) (pos12 d q) hp = q := by
  ext
  simp only [toDisk12, pos12, portOf12]
  clear hp
  have := q.isLt
  by_cases hd : d ⟨q.val / 4, by omega⟩ = true <;> simp [hd] <;> omega

/-- Strand interval involution on the two-level pair-of-pants theta spine with edge directions
`d : Fin 3 → Bool`. -/
def astraIota (d : Fin 3 → Bool) (x : Σ _ : Fin 3 × Bool, Fin 8) :
    Σ _ : Fin 3 × Bool, Fin 8 :=
  let q := astraDisk (toDisk12 d x.1.1 (footPos x.2) (footPos_lt x.2))
  ⟨(portOf12 q, x.1.2), mkFoot (footLevel x.2) (pos12 d q) (pos12_lt d q)⟩

/-- Two-vertex, three-edge pair-of-pants theta spine carrying the 12-point multicurve `2a + 2b + 2c`
on both levels (`8` bent feet per edge, `24` feet per vertex disk), parameterized by any choice of
transverse edge directions `d : Fin 3 → Bool`. -/
def astraThetaSpine (d : Fin 3 → Bool) : Spine (Fin 3) where
  k _ := 8
  ι := astraIota d
  ι_ι x := by
    rcases x with ⟨⟨e, s⟩, i⟩
    simp [astraIota]
  ι_edge x := by
    have h := astraDisk_port_ne (toDisk12 d x.1.1 (footPos x.2) (footPos_lt x.2))
    simpa [astraIota] using h

/-- Underlying point on `Fin 12` of a port foot of `astraThetaSpine d`. -/
def diskCoord (d : Fin 3 → Bool) (x : (astraThetaSpine d).PFoot) : Fin 12 :=
  toDisk12 d x.1.1 (footPos x.2) (footPos_lt x.2)

@[simp]
theorem diskCoord_ι (d : Fin 3 → Bool) (x : (astraThetaSpine d).PFoot) :
    diskCoord d ((astraThetaSpine d).ι x) = astraDisk (diskCoord d x) := by
  simp [diskCoord, astraThetaSpine, astraIota]

/-- Every closed curve component on `astraThetaSpine d` returns to its starting foot after two
steps (the two vertex-disk reversals around each boundary-parallel loop cancel). -/
theorem astraTheta_step_two (d : Fin 3 → Bool) :
    ∀ x : (astraThetaSpine d).PFoot,
      (astraThetaSpine d).step ((astraThetaSpine d).step x) = x := by
  rintro ⟨⟨e, s⟩, (i : Fin 8)⟩
  simp [Spine.step, astraThetaSpine, astraIota]

/-- Surface-oriented vertex-disk planarity data for `astraThetaSpine d`: the `false` vertex disk is
ordered counter-clockwise by `q ∈ 0..11`, while the `true` vertex disk carries the mirror surface
orientation `11 - q` with opposite port orientation `!(d e)`. -/
def astraThetaDiskPlanar (d : Fin 3 → Bool) : (astraThetaSpine d).DiskPlanar Bool where
  level x := footLevel x.2
  pos x := footPos x.2
  split _ := 4
  vertex P := P.2
  diskPos x := if x.1.2 then 11 - (diskCoord d x).val else (diskCoord d x).val
  orient P := if P.2 then !(d P.1) else d P.1
  level_side _ _ _ := rfl
  pos_side _ _ _ := rfl
  level_ι x := by simp [astraThetaSpine, astraIota]
  vertex_ι _ := rfl
  port_orient := by
    intro x y _ hp _
    rcases x with ⟨⟨e, s⟩, i⟩
    rcases y with ⟨⟨e', s'⟩, j⟩
    cases hp
    have hi := footPos_lt i
    have hj := footPos_lt j
    cases s <;> cases hde : d e <;> simp [diskCoord, toDisk12, hde] <;> omega
  port_disjoint := by
    intro a b hv hne
    rcases a with ⟨⟨ea, sa⟩, ia⟩
    rcases b with ⟨⟨eb, sb⟩, ib⟩
    cases hv
    have he : ea.val ≠ eb.val := fun h ↦ hne (congrArg (·, sa) (Fin.ext h))
    have hia := footPos_lt ia
    have hib := footPos_lt ib
    cases sa <;> simp only [diskCoord, toDisk12, ↓reduceIte, Bool.false_eq_true] <;>
      split_ifs <;> omega
  port_contiguous := by
    intro a b c hv hac hab hbc
    rcases a with ⟨⟨ea, sa⟩, ia⟩
    rcases b with ⟨⟨eb, sb⟩, ib⟩
    rcases c with ⟨⟨ec, sc⟩, ic⟩
    cases hv
    cases hac
    have hia := footPos_lt ia
    have hib := footPos_lt ib
    have hic := footPos_lt ic
    have heb : eb.val = ea.val := by
      cases sa <;> simp only [diskCoord, toDisk12, ↓reduceIte, Bool.false_eq_true] at hab hbc <;>
        split_ifs at hab hbc <;> omega
    exact congrArg (·, sa) (Fin.ext heb)
  noncrossing := by
    intro x y hv _ hxy hyι
    have hs : x.1.2 = y.1.2 := hv
    have hιs : ((astraThetaSpine d).ι x).1.2 = x.1.2 := rfl
    have hιys : ((astraThetaSpine d).ι y).1.2 = y.1.2 := rfl
    cases hxs : x.1.2
    · have hys : y.1.2 = false := hs.symm.trans hxs
      simp only [hxs, hys, hιs.trans hxs, hιys.trans hys, Bool.false_eq_true, ↓reduceIte,
        diskCoord_ι] at hxy hyι ⊢
      exact astraDisk.nest' (diskCoord d x) (diskCoord d y) hxy hyι
    · have hys : y.1.2 = true := hs.symm.trans hxs
      simp only [hxs, hys, hιs.trans hxs, hιys.trans hys, ↓reduceIte, diskCoord_ι] at hxy hyι ⊢
      have hqx := (diskCoord d x).isLt
      have hqy := (diskCoord d y).isLt
      have hqιx := (astraDisk (diskCoord d x)).isLt
      have hqιy := (astraDisk (diskCoord d y)).isLt
      have h1 : astraDisk (diskCoord d x) < diskCoord d y := by change (_ : ℕ) < _; omega
      have h2 : diskCoord d y < astraDisk (astraDisk (diskCoord d x)) := by
        rw [astraDisk.invol]
        change (_ : ℕ) < _
        omega
      have key := astraDisk.nest' (astraDisk (diskCoord d x)) (diskCoord d y) h1 h2
      rw [astraDisk.invol] at key
      have k1 : (astraDisk (diskCoord d x)).val < (astraDisk (diskCoord d y)).val := key.1
      have k2 : (astraDisk (diskCoord d y)).val < (diskCoord d x).val := key.2
      omega
  level_iff _ _ i := by simp [footLevel]
  pos_first _ _ i j hi hj := by
    simp only [footLevel, decide_eq_false_iff_not, not_le] at hi hj
    simp only [footPos, hi, hj, ↓reduceIte]
    rfl
  pos_second _ _ i j hi hj := by
    simp only [footLevel, decide_eq_true_eq] at hi hj
    have hi' : ¬ i.val < 4 := by omega
    have hj' : ¬ j.val < 4 := by omega
    simp only [footPos, hi', hj', ↓reduceIte]
    have := i.isLt
    have := j.isLt
    exact ⟨fun h ↦ by change (_ : ℕ) < _; omega, fun h ↦ by change (_ : ℕ) < _ at h; omega⟩

/-- Repaired `Spine.Planar` instance for the 12-point pair-of-pants theta spine, valid for all
eight choices of edge transverse directions `d : Fin 3 → Bool`. -/
def astraThetaPlanar (d : Fin 3 → Bool) : (astraThetaSpine d).Planar :=
  (astraThetaDiskPlanar d).toPlanar

/-- Recovery of `same_order` on `astraThetaSpine d` for every `d : Fin 3 → Bool`. -/
theorem astraTheta_same_order (d : Fin 3 → Bool) (n : ℕ) :
    ∀ x y x' y' : (astraThetaSpine d).PFoot, x.1 = y.1 → x'.1 = x.1 → y'.1 = x.1 →
      (astraThetaPlanar d).level x = (astraThetaPlanar d).level y →
      (astraThetaPlanar d).level x' = (astraThetaPlanar d).level y' →
      (∀ j, ((astraThetaSpine d).step^[j] x').1 = ((astraThetaSpine d).step^[j] x).1) →
      (∀ j, ((astraThetaSpine d).step^[j] y').1 = ((astraThetaSpine d).step^[j] y).1) →
      ((astraThetaSpine d).step^[n] x).1 ≠ ((astraThetaSpine d).step^[n] y).1 →
      ((astraThetaPlanar d).pos x < (astraThetaPlanar d).pos y ↔
        (astraThetaPlanar d).pos x' < (astraThetaPlanar d).pos y') :=
  (astraThetaPlanar d).same_order n

/-- Recovery of `nonInterleaving_track` on `astraThetaSpine d` for every `d : Fin 3 → Bool` and
every edge `e : Fin 3`. -/
theorem astraTheta_nonInterleaving_track (d : Fin 3 → Bool) (e : Fin 3) :
    NonInterleaving ((astraThetaSpine d).track e) :=
  (astraThetaPlanar d).nonInterleaving_track e

/-- Recovery of `trackwiseEquiv` on `astraThetaSpine d` for every `d : Fin 3 → Bool` and every edge
`e : Fin 3`. -/
def astraThetaTrackwiseEquiv (d : Fin 3 → Bool) (e : Fin 3) :
    {m : Matching 8 // ∀ i, (astraThetaSpine d).track e (m i) = (astraThetaSpine d).track e i} ≃
      TrackwiseMatching ((astraThetaSpine d).track e) :=
  (astraThetaPlanar d).trackwiseEquiv e

end ExoticS4.Spikes.S1
