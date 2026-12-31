import GaussianModel.FormsAsCovers.NearClass.ProductWithLine.Tower
import GaussianModel.FormsAsCovers.NearClass.ProductWithLine.DirectImage
import GaussianModel.FormsAsCovers.NearClass.ProductWithLine.CentralChargeLift

noncomputable section

namespace FormsAsCovers.Near.Line
open GaussianFoundations.Laurent Filter Topology Grand.Limit FormsAsCovers.Graph Tests FormsAsCovers.Near.Lift
open Grand (PolyFun)
open Grand.Variety (late)
open Infinity.Norm (Setup)
variable {K P : Type} [OpField K] {d : ℕ} [Meets d P]

variable (K P) in
def stages : Filter (ℕ → Stage K P) := countableGenerate ((fun v => {S | ∀ᶠ n in late, (S n).Has v}) '' (units P : Set (P → ℝ)))

instance : CountableInterFilter (stages K P) := inferInstanceAs (CountableInterFilter (countableGenerate _))

theorem eventually_stages {p : (ℕ → Stage K P) → Prop} : (∀ᶠ S in stages K P, p S) ↔
    ∃ s ⊆ (units P : Set (P → ℝ)), s.Countable ∧ ∀ S : ℕ → Stage K P, (∀ v ∈ s, ∀ᶠ n in late, (S n).Has v) → p S := by
  refine ⟨fun h => ?_, fun ⟨s, l, c, h⟩ => ((eventually_countable_ball (l := stages K P) c).2 fun v m => CountableGenerateSets.basic ⟨v, l m, rfl⟩).mono h⟩
  obtain ⟨S, l, c, k⟩ := mem_countableGenerate_iff.1 h
  choose! u m e using l
  exact ⟨u '' S, Set.image_subset_iff.2 m, c.image u, fun T h => k fun s m => e m ▸ h _ ⟨s, m, rfl⟩⟩

variable [Algebra ℚ K] {Y : Tests.Space (P × ℝ)} {Z τ : P × ℝ → ℝ} {H : P → ℝ}

end FormsAsCovers.Near.Line
