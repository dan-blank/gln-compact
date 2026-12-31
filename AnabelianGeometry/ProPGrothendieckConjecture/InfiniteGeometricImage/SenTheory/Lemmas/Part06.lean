import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Lemmas.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part14

noncomputable section
namespace ProPGrothendieck.SO.G
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.T.K ProPGrothendieck.CurveTowers.C Filter
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {s : F}
theorem d0_ind (P : (Qb p)⟮s⟯ → Prop) (c : ∀ c, P (algebraMap (Qb p) _ c)) (l : ∀ c, P (AdjoinSimple.gen _ s - algebraMap (Qb p) _ c)) (m : ∀ a b, P a → P b → P (a * b)) (i : ∀ a, P a → P a⁻¹) (a) : P a :=
  (CurveTowers.U.adjoin_simple_induction_linear_factors₂ (fun a => ∃ m, P ⟨a, m⟩) (fun x => ⟨_, c x⟩) (fun x => ⟨_, l x⟩) (fun _ _ a b => ⟨_, m _ _ a.2 b.2⟩) (fun _ a => ⟨_, i _ a.2⟩) a.2).2
end ProPGrothendieck.SO.G
