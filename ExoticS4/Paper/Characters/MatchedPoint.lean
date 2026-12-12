module

public import ExoticS4.Paper.Characters.SatellitePoint
public import ExoticS4.Paper.MatchedPin

/-!
# Simultaneous realization of the three external characters

The square algebra of X l.2130–2138 is indexed by the existing external words
of all three bars. The two knot bars require identifications with the satellite
presentations preserving their marked words; on the handlebody the first
constituent is already surjective.
-/

@[expose] public section

namespace ExoticS4.Characters.MatchedPoint

open KnotBar.Satellite SatelliteRealization SweepAlgebra SL2

local notation "SL" R => Matrix.SpecialLinearGroup (Fin 2) R

/-- The two group-presentation comparisons used in X l.857–888, 956–961, one
for each knot bar. These are geometric data on the existing `BarGroups`. -/
structure KnotBarPresentation (B : BarGroups) (i : Fin 2) where
  /-- Meridian on the link component being satellited. -/
  mD : B.piece i.castSucc 1
  /-- Signed longitude on the link component being satellited. -/
  lD : B.piece i.castSucc 1
  /-- Meridian on the crossing circle. -/
  mJ : B.piece i.castSucc 1
  /-- Longitude on the crossing circle. -/
  lJ : B.piece i.castSucc 1
  /-- Meridian on the companion. -/
  mT : B.piece i.castSucc 2
  /-- Longitude on the companion. -/
  lT : B.piece i.castSucc 2
  /-- The peripheral pair on the satellited component commutes. -/
  peripheralD : Commute lD mD
  /-- The crossing-circle peripheral pair commutes. -/
  peripheralJ : Commute mJ lJ
  /-- The companion peripheral pair commutes. -/
  peripheralT : Commute lT mT
  /-- The free-pair generators correspond to the two marked self circles. -/
  freeBasis : FreeGroup (Fin 2) ≃* B.piece i.castSucc 0
  /-- The bar group with the two successive peripheral identifications. -/
  equiv : BarGroupOf mD mJ lJ mT lT ≃* B.H i.castSucc
  /-- The presentation comparison preserves the link-group inclusion. -/
  link_word : ∀ g, equiv (SatelliteRealization.KnotBar.knot (link mJ lJ mT lT mD)
    (link mJ lJ mT lT g)) = B.incl i.castSucc 1 g
  /-- The presentation comparison preserves the companion inclusion. -/
  companion_word : ∀ g, equiv (SatelliteRealization.KnotBar.knot (link mJ lJ mT lT mD)
    (companion mJ lJ mT lT g)) = B.incl i.castSucc 2 g
  /-- The presentation comparison reads free words in the chosen free basis. -/
  free_word : ∀ w, equiv (SatelliteRealization.KnotBar.free (link mJ lJ mT lT mD) w) =
    B.incl i.castSucc 0 (freeBasis w)
  /-- The first free generator represents the first marked self circle. -/
  first_self : B.incl i.castSucc 0 (freeBasis (FreeGroup.of 0)) = B.selfA i.castSucc
  /-- The second free generator represents the second marked self circle. -/
  second_self : B.incl i.castSucc 0 (freeBasis (FreeGroup.of 1)) = B.selfB i.castSucc
  /-- The crossing-circle longitude is the recorded companion gluing meridian. -/
  crossing_meridian : B.incl i.castSucc 1 lJ = B.gluingMeridian i
  /-- The chosen signed longitude agrees with one orientation of the marked longitude. -/
  longitude : B.incl i.castSucc 1 lD = B.long i.castSucc ∨
    B.incl i.castSucc 1 lD = (B.long i.castSucc)⁻¹
  /-- The external circle is the commutator of the first self circle and signed longitude. -/
  external_circle : B.ext i.castSucc =
    B.selfA i.castSucc * B.incl i.castSucc 1 lD *
      (B.selfA i.castSucc)⁻¹ * (B.incl i.castSucc 1 lD)⁻¹

variable {B : BarGroups} {A K : Type} [CommRing A] [Field K]

namespace KnotBarPresentation

variable {i : Fin 2} (P : KnotBarPresentation B i)

local notation "ιL" => link P.mJ P.lJ P.mT P.lT
local notation "ιT" => companion P.mJ P.lJ P.mT P.lT
local notation "ιK" => SatelliteRealization.KnotBar.knot (ιL P.mD)
local notation "ιF" => SatelliteRealization.KnotBar.free (ιL P.mD)

/-- In the satellite presentation the meridian on the link side is the
product of the two marked self circles. -/
theorem meridian_word : B.incl i.castSucc 1 P.mD = B.selfA i.castSucc * B.selfB i.castSucc := by
  rw [← P.link_word, ← SatelliteRealization.KnotBar.free_pair, map_mul, map_mul,
    P.free_word, P.free_word, P.first_self, P.second_self]

/-- Transfer realization on the presented knot bar to its marked geometric group. -/
theorem exists_rep_at_point [IsAlgClosed K] [CharZero K] (u : B.H i.castSucc →* SL A)
    (S : Subring A) (ψ : S →+* K) (h : ∀ e : ExternalWord B i.castSucc, tr (u e.eval) ∈ S)
    (hJ : ψ ⟨_, h (.piece 1 P.lJ)⟩ ^ 2 ≠ 4) (hD : ψ ⟨_, h (.piece 1 P.mD)⟩ ^ 2 ≠ 4) :
    ∃ ρ : B.H i.castSucc →* SL K,
      ∀ e : ExternalWord B i.castSucc, tr (ρ e.eval) = ψ ⟨_, h e⟩ := by
  let U := u.comp P.equiv.toMonoidHom
  have hl (g) : U (ιK (ιL g)) = u (B.incl i.castSucc 1 g) := congrArg u (P.link_word g)
  have ht (g) : U (ιK (ιT g)) = u (B.incl i.castSucc 2 g) := congrArg u (P.companion_word g)
  have hf (w) : U (ιF w) = u (B.incl i.castSucc 0 (P.freeBasis w)) :=
    congrArg u (P.free_word w)
  let a := ιF (FreeGroup.of 0)
  let l := ιK (ιL P.lD)
  have hd : P.equiv (a * l * a⁻¹ * l⁻¹) = B.ext i.castSucc := by
    simp only [a, l, map_mul, map_inv, P.free_word, P.first_self, P.link_word, P.external_circle]
  obtain ⟨r, rL, rT, rF, rd⟩ := exists_knotBar_rep_at_point P.mD P.mJ P.lJ P.mT P.lT P.lD U S ψ
    (fun g => hl g ▸ h (.piece 1 g)) (fun g => ht g ▸ h (.piece 2 g))
    (fun w => hf w ▸ h (.piece 0 (P.freeBasis w)))
    (show tr (u (P.equiv _)) ∈ S from hd ▸ h .circle) P.peripheralJ P.peripheralT P.peripheralD
    (by simpa only [hl, ExternalWord.eval] using hJ)
    (by simpa only [hl, ExternalWord.eval] using hD)
  let ρ := r.comp P.equiv.symm.toMonoidHom
  have transfer (x : _) {y : B.H i.castSucc} (hy : P.equiv x = y) (hx : tr (U x) ∈ S)
      (hyS : tr (u y) ∈ S) (hr : tr (r x) = ψ ⟨_, hx⟩) :
      tr (ρ y) = ψ ⟨_, hyS⟩ := by
    subst y
    change tr (r (P.equiv.symm (P.equiv x))) = _
    rw [P.equiv.symm_apply_apply]
    exact hr
  refine ⟨ρ, ?_⟩
  rintro (⟨j, g⟩ | ⟨⟩)
  · fin_cases j
    · obtain ⟨w, rfl⟩ := P.freeBasis.surjective g
      exact transfer _ (P.free_word _) _ _ (rF w)
    · exact transfer _ (P.link_word _) _ _ (rL g)
    · exact transfer _ (P.companion_word _) _ _ (rT g)
  · exact transfer _ hd _ _ rd

end KnotBarPresentation

section External

variable {V W : Type}

/-- The polygon table is preserved whenever equal values on external words
remain equal. Membership of the self circles in the free piece is supplied
by the existing marking. -/
private theorem polygonMatched_of_external {v : ∀ i, B.H i → V} {w : ∀ i, B.H i → W}
    {t : Fin 4 → V} (hm : PolygonMatched B v t)
    (h : ∀ i (e : ExternalWord B i) j (f : ExternalWord B j),
      v i e.eval = v j f.eval → w i e.eval = w j f.eval) :
    ∃ t', PolygonMatched B w t' := by
  have selfA (i) : ∃ e : ExternalWord B i, e.eval = B.selfA i := by
    obtain ⟨a, ha⟩ := (B.self_mem i).1
    exact ⟨.piece 0 a, ha⟩
  have selfB (i) : ∃ e : ExternalWord B i, e.eval = B.selfB i := by
    obtain ⟨b, hb⟩ := (B.self_mem i).2
    exact ⟨.piece 0 b, hb⟩
  have circle (i) : ∃ e : ExternalWord B i, e.eval = B.ext i := ⟨.circle, rfl⟩
  have transfer {i j : Fin 3} {x : B.H i} {y : B.H j}
      (hx : ∃ e : ExternalWord B i, e.eval = x) (hy : ∃ e : ExternalWord B j, e.eval = y)
      (he : v i x = v j y) : w i x = w j y := by
    obtain ⟨e, rfl⟩ := hx
    obtain ⟨f, rfl⟩ := hy
    exact h i e j f he
  refine ⟨![w 0 (B.selfA 0), w 0 (B.selfB 0), w 1 (B.selfA 1), w 1 (B.selfB 1)], ?_⟩
  exact ⟨⟨rfl, transfer (selfB 2) (selfA 0) (hm.p0.2.1.trans hm.p0.1.symm),
      transfer (circle 0) (selfA 0) (hm.p0.2.2.trans hm.p0.1.symm)⟩,
    ⟨rfl, transfer (circle 1) (selfB 0) (hm.p1.2.trans hm.p1.1.symm)⟩,
    ⟨rfl, transfer (selfA 2) (selfA 1) (hm.p2.2.trans hm.p2.1.symm)⟩,
    ⟨rfl, transfer (circle 2) (selfB 1) (hm.p3.2.trans hm.p3.1.symm)⟩⟩

end External

variable (u : ∀ i, B.H i →* SL A)

/-- The ordinary external traces of all three universal bar representations. -/
def externalTraces (e : Σ i, ExternalWord B i) : A := tr (u e.1 e.2.eval)

variable (R : Type) [CommRing R] [Algebra R A]

/-- The squared symbol in the common external algebra for the word `e`. -/
def squareSymbol (i) (e : ExternalWord B i) :
    squareAlgebra (R := R) (externalTraces u) :=
  ⟨externalTraces u ⟨i, e⟩ ^ 2, Algebra.subset_adjoin ⟨⟨i, e⟩, rfl⟩⟩

/-- Realization (R2) of X l.2130–2138, blueprint §3.3. A single point of the
common squared-trace algebra gives a matched triple realizing every external
squared trace. The two knot bars are supplied with their marked group
presentations, and the original family satisfies the polygon matching equations. -/
theorem exists_polygonMatched_at_squarePoint [CharZero K]
    (P : ∀ i : Fin 2, KnotBarPresentation B i)
    (χ : squareAlgebra (R := R) (externalTraces u) →+* K)
    (hJ : ∀ i : Fin 2, χ (squareSymbol u R i.castSucc (.piece 1 (P i).lJ)) ≠ 4)
    (hD : ∀ i : Fin 2, χ (squareSymbol u R i.castSucc (.piece 1 (P i).mD)) ≠ 4)
    {t : Fin 4 → A} (hm : PolygonMatched B (fun i g => tr (u i g) ^ 2) t) :
    ∃ (ρ : ∀ i, B.H i →* SL (AlgebraicClosure K)) (t' : Fin 4 → AlgebraicClosure K),
      PolygonMatched B (fun i g => tr (ρ i g) ^ 2) t' ∧
      ∀ i (e : ExternalWord B i), tr (ρ i e.eval) ^ 2 =
        algebraMap K (AlgebraicClosure K) (χ (squareSymbol u R i e)) := by
  let S := (traceAlgebra (R := R) (externalTraces u)).toSubring
  obtain ⟨ψ, hψ, _⟩ := exists_trace_point (externalTraces u) χ
  have mem (i) (e : ExternalWord B i) : tr (u i e.eval) ∈ S :=
    Algebra.subset_adjoin ⟨⟨i, e⟩, rfl⟩
  have sq (i) (e : ExternalWord B i) : ψ ⟨_, mem i e⟩ ^ 2 =
      algebraMap K (AlgebraicClosure K) (χ (squareSymbol u R i e)) := by
    rw [← map_pow]
    exact DFunLike.congr_fun hψ (squareSymbol u R i e)
  have reg (i) (e : ExternalWord B i) (h : χ (squareSymbol u R i e) ≠ 4) :
      ψ ⟨_, mem i e⟩ ^ 2 ≠ 4 := by
    rw [sq]
    intro he
    apply h
    exact (algebraMap K (AlgebraicClosure K)).injective (by simpa only [map_ofNat] using he)
  have bars : ∀ i, ∃ ρ : B.H i →* SL (AlgebraicClosure K),
      ∀ e : ExternalWord B i, tr (ρ e.eval) = ψ ⟨_, mem i e⟩ := by
    refine Fin.lastCases ?_ (fun i => ?_)
    · have h45 (g : B.H 2) : tr (u 2 g) ∈ S := by
        obtain ⟨a, rfl⟩ := B.handle_surjective g
        exact mem 2 (.piece 0 a)
      obtain ⟨ρ, _, hr⟩ := RankTwoTrace.exists_specialLinearRep_of_matrix_point (u 2) S h45 ψ
      exact ⟨ρ, fun e => hr e.eval⟩
    · exact (P i).exists_rep_at_point (u i.castSucc) S ψ (mem i.castSucc)
        (reg _ _ (hJ i)) (reg _ _ (hD i))
  choose ρ hr using bars
  have squares (i) (e : ExternalWord B i) : tr (ρ i e.eval) ^ 2 =
      algebraMap K (AlgebraicClosure K) (χ (squareSymbol u R i e)) :=
    (congrArg (· ^ 2) (hr i e)).trans (sq i e)
  obtain ⟨t', hmatch⟩ := polygonMatched_of_external
    (w := fun i g => tr (ρ i g) ^ 2) hm (by
      intro i e j f he
      rw [squares, squares]
      exact congrArg (fun z => algebraMap K (AlgebraicClosure K) (χ z)) (Subtype.ext he))
  exact ⟨ρ, t', hmatch, squares⟩

/-- Realization (R2) of X l.2130–2138 for bars with one vertex group. If the first
constituent of every bar surjects onto the bar group, as for the product bar `45`
(`BarGroups.handle_surjective`), a point of the common squared-trace algebra gives a matched
triple realizing every external squared trace. No gluing of constituent representations
occurs, so no regularity of a gluing meridian is needed. -/
theorem exists_polygonMatched_at_squarePoint_of_surjective [CharZero K]
    (hsurj : ∀ i, Function.Surjective (B.incl i 0))
    (χ : squareAlgebra (R := R) (externalTraces u) →+* K)
    {t : Fin 4 → A} (hm : PolygonMatched B (fun i g => tr (u i g) ^ 2) t) :
    ∃ (ρ : ∀ i, B.H i →* SL (AlgebraicClosure K)) (t' : Fin 4 → AlgebraicClosure K),
      PolygonMatched B (fun i g => tr (ρ i g) ^ 2) t' ∧
      ∀ i (e : ExternalWord B i), tr (ρ i e.eval) ^ 2 =
        algebraMap K (AlgebraicClosure K) (χ (squareSymbol u R i e)) := by
  let S := (traceAlgebra (R := R) (externalTraces u)).toSubring
  obtain ⟨ψ, hψ, _⟩ := exists_trace_point (externalTraces u) χ
  have mem (i) (e : ExternalWord B i) : tr (u i e.eval) ∈ S :=
    Algebra.subset_adjoin ⟨⟨i, e⟩, rfl⟩
  have sq (i) (e : ExternalWord B i) : ψ ⟨_, mem i e⟩ ^ 2 =
      algebraMap K (AlgebraicClosure K) (χ (squareSymbol u R i e)) := by
    rw [← map_pow]
    exact DFunLike.congr_fun hψ (squareSymbol u R i e)
  have bars : ∀ i, ∃ ρ : B.H i →* SL (AlgebraicClosure K),
      ∀ e : ExternalWord B i, tr (ρ e.eval) = ψ ⟨_, mem i e⟩ := by
    intro i
    have hall (g : B.H i) : tr (u i g) ∈ S := by
      obtain ⟨a, rfl⟩ := hsurj i g
      exact mem i (.piece 0 a)
    obtain ⟨ρ, _, hr⟩ := RankTwoTrace.exists_specialLinearRep_of_matrix_point (u i) S hall ψ
    exact ⟨ρ, fun e => hr e.eval⟩
  choose ρ hr using bars
  have squares (i) (e : ExternalWord B i) : tr (ρ i e.eval) ^ 2 =
      algebraMap K (AlgebraicClosure K) (χ (squareSymbol u R i e)) :=
    (congrArg (· ^ 2) (hr i e)).trans (sq i e)
  obtain ⟨t', hmatch⟩ := polygonMatched_of_external
    (w := fun i g => tr (ρ i g) ^ 2) hm (by
      intro i e j f he
      rw [squares, squares]
      exact congrArg (fun z => algebraMap K (AlgebraicClosure K) (χ z)) (Subtype.ext he))
  exact ⟨ρ, t', hmatch, squares⟩

end ExoticS4.Characters.MatchedPoint
