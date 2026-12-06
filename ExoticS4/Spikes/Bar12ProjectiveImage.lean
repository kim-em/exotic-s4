import ExoticS4.Paper.Characters.FiniteProjectiveImage
import ExoticS4.Spikes.LinkGram

/-!
# A word certificate for the bar 12 link zone

At the mod-41 specialization of the marked link presentation, both opposite
unit transvections are realized by actual link words. This checks the individual
projective image in that specialization of the middle zone (X l.1497–1503,
1537–1552).
-/

namespace ExoticS4.Spikes.FiniteProjectiveImage

open Matrix Module Characters KnotBar.Satellite

local notation "F" => ZMod 41
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

/-- The upper root word in the middle zone of X l.1497–1503 and l.1546–1552. -/
def bar12UpperWord : LinkGroup :=
  let u := LinkGroup.u
  let v := LinkGroup.v
  let m := LinkGroup.mJ
  v⁻¹ * u * v * m⁻¹ * u * m ^ 2 * v⁻¹

/-- The lower root word in the middle zone of X l.1497–1503 and l.1546–1552. -/
def bar12LowerWord : LinkGroup :=
  LinkGroup.v * LinkGroup.u * (LinkGroup.v⁻¹) ^ 3 * LinkGroup.mJ⁻¹

/-- The two marked words evaluate to the unit transvections on the certified
bar 12 link branch (X l.1009–1027, 1546–1552). -/
theorem bar12_root_words :
    LinkGram.linkRep 1 bar12UpperWord =
      SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : F) ∧
    LinkGram.linkRep 1 bar12LowerWord =
      SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (1 : F) := by
  constructor <;> simp only [bar12UpperWord, bar12LowerWord, LinkGroup.u, LinkGroup.v,
    LinkGroup.mJ, map_mul, map_inv, map_pow, LinkGram.linkRep, PresentedGroup.toGroup.of]
  all_goals decide +kernel

/-- The individual surjection of X l.1546–1552 at the mod-41 bar 12 link
specialization, using the basis consisting of `1`. -/
theorem bar12_projective_surjective :
    Function.Surjective ((projectiveQuotient F).comp (LinkGram.linkRep 1)) := by
  apply surjective_projective_of_root_words (Basis.singleton Unit F)
  · intro i
    exact ⟨bar12UpperWord, by simpa using congrArg (projectiveQuotient F) bar12_root_words.1⟩
  · intro i
    exact ⟨bar12LowerWord, by simpa using congrArg (projectiveQuotient F) bar12_root_words.2⟩

end ExoticS4.Spikes.FiniteProjectiveImage
