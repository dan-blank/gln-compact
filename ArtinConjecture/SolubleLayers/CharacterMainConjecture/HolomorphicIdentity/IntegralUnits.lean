import ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Defs
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity
open Filter Lines
open PadicHodge (Qp Γ epsL)
open scoped SpreadingBranches

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T : Set (Place p)} {F : Z.Flip B} {τ : GQ}

open P.Disc in
variable (p) in
def boundedSeries₂ (σ : Type) [Fintype σ] : Subalgebra (𝕌 p) (MvPowerSeries σ (𝕌 p)) where
  carrier := {a | P.Bdd a}
  algebraMap_mem' c := ⟨‖c‖, fun m => by classical rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C]; split_ifs <;> simp⟩
  add_mem' := fun ⟨M, h⟩ ⟨N, k⟩ => ⟨M + N, fun m => norm_add_le_of_le (h m) (k m)⟩
  mul_mem' := fun ⟨M, h⟩ ⟨N, k⟩ => ⟨|M * N|, fun m => by
    classical rw [MvPowerSeries.coeff_mul]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (abs_nonneg _) fun _ _ => (norm_mul_le_of_le (h _) (k _)).trans (le_abs_self _)⟩

open P.Disc in
variable (p) in
def boundedSeriesFunctions (σ : Type) [Fintype σ] : Subalgebra (𝕌 p) (P.Chars p σ → 𝕌 p) where
  carrier := {y | ∃ a, P.Bdd a ∧ ∀ ξ, y ξ = P.ev a ξ}
  algebraMap_mem' c := ⟨.C c, (boundedSeries₂ p σ).algebraMap_mem c, by simp⟩
  add_mem' := fun ⟨a, h, e⟩ ⟨b, k, f⟩ => ⟨a + b, (boundedSeries₂ p σ).add_mem h k, fun ξ => by rw [add_ev h k, Pi.add_apply, e, f]⟩
  mul_mem' := fun ⟨a, h, e⟩ ⟨b, k, f⟩ => ⟨a * b, (boundedSeries₂ p σ).mul_mem h k, fun ξ => by rw [mul_ev h k, Pi.mul_apply, e, f]⟩

def atPt {O : Subalgebra (𝕌 p) (Z.Twist K → 𝕌 p)} (χ : Z.Twist K) : O →+* 𝕌 p := (Pi.evalRingHom _ χ).comp O.val.toRingHom

variable (T) in
structure Pres (fr : Frame t K) (i : Fin fr.n) where
  x : Fin ((fr.H i).index + 2) → fr.H i
  r : Fin ((fr.H i).index + 2) → Iwasawa ℤ_[p] (Cl K.toSubgroup T)
  u : Γ p → Fin ((fr.H i).index + 2) → Iwasawa ℤ_[p] (Cl K.toSubgroup T)
  u_x : ∀ k, u (x k) = Pi.single k 1
  span : Ideal.span (.range r) = .span (.range fun g : fr.H i =>
    Iwasawa.of ℤ_[p] (toCl _ T (inK _ (decAt B (fr.base i) g))) - algebraMap ℤ_[p] _ (ArtinSoluble.eps p (decAt B (fr.base i) g)))
  iff : ∀ χ, IsPt T χ → ∀ y : _ →+* Qp p, (∀ a, emb (y a) = ev T ℤ_[p] χ a) → ∀ h, h ∈ P.Z1 (fr.H i) (P.ofChar (fr.loc χ i)) ↔
    (y ∘ r ⬝ᵥ fun k => h (x k)) = 0 ∧ ∀ g ∈ fr.H i, h g = y ∘ u g ⬝ᵥ fun k => h (x k)

end ArtinSoluble.C.Mix.HolomorphicIdentity
