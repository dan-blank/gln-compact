import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.RayExistence

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Matrix
open Weak (ample isConvex_of_ample)
open Products.Lat (Divides)
open Robustness.Link.Wide (OnBase)
open Diagonal.PartialClassEmbedding (ground_mem)
local notation "I" => ℕ × ℕ × ℕ
local notation "Cvx" => Grand.Limit.IsConvex
variable {B : Ground} {P : Type} [Limit.Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {o Z : Deg H} {𝓑 : ∀ n, Submodule ℚ (X.E n)}
local notation "𝐡" => Tests.Space.polar H

variable (Y) in
def rooted : Subring.center X.self.Ring →+* Subring.center Y.Ring := (Diagonal.PartialClassEmbedding.ground Y).restrict _ _ fun s c => Subring.mem_center_iff.2 fun t =>
  Language.Thick.commute_tower (S := .univ) Y.tower (Nominal.lies t) (.of_fixed fun g => funext fun n =>
    (_root_.map_smul (UltraPower.map late Y.change.hom) g (s n)).symm.trans (congrArg _ (congrFun (Inner.central_fixed g ⟨s, c⟩) n)))

variable (Y) in
theorem exists_rooted {v} (c : Cvx v) : ∃ z : Fin (d + 1) → _, Divides Y z v (d • v) ∧ ∀ j, ∃ w : Subring.center X.self.Ring, w.1 ∈ X.self.all.sec v ∧ rooted Y w = z j := by
  obtain ⟨z, h, m⟩ := Diagonal.PartialClassEmbedding.exists_ground Y c
  refine ⟨z, ⟨(m · |>.1), fun D k s m => ?_⟩, fun j => ?_⟩
  · obtain ⟨b, m, e⟩ := Model.exists_sum_of_koszul (N := fun j => Y.all.sec (D + j • v)) (s := s) (by rwa [succ_nsmul, ← add_assoc]) fun _ => Model.Over.koszul_of_isChart h k
    exact ⟨b, m, e ▸ Finset.sum_congr rfl fun j _ => (Subring.mem_center_iff.1 (z j).2 _).symm⟩
  obtain ⟨w, sec, e⟩ := (m j).2
  have inj : Function.Injective (Diagonal.PartialClassEmbedding.ground Y) := (UltraPower.map late Y.change.hom).injective.comp_left
  exact ⟨⟨w, Subring.mem_center_iff.2 fun t => inj (by rw [RingHom.map_mul, RingHom.map_mul, e, Subring.mem_center_iff.1 (z j).2])⟩, sec, Subtype.ext e⟩

end FormsAsCovers.Summit.Prime
