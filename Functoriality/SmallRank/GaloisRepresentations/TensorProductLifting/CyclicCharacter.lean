import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KroneckerProduct
import Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InductiveStep
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.ChangeOfTypes
import Functoriality.SmallRank.Statements.TensorProductLifting.Defs
section

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World GaloisComparison

namespace TensorProductLifting
variable {m l : ℕ} [Fact l.Prime] {F F' E₀ : Fld} {σ : Fin m → G} {W : World m}

lemma Cyc.le (h : Cyc m F F' E₀ σ) : F ⊔ E₀ ≤ F' ⊔ E₀ := sup_le_sup_right h.sol.1 _
lemma Cyc.conjugation₂ (h : Cyc m F F' E₀ σ) (hE : ImaginaryQuadratic E₀) {a g : G} (ha : a ∈ Gal (F ⊔ E₀))
    (hg : g ∈ Gal (F' ⊔ E₀)) : a⁻¹ * g * a ∈ Gal (F' ⊔ E₀) := by
  obtain ⟨ξ, h1, h2, -⟩ := h.hom
  have a1 := Gal_sup_le_left ha
  have g1 : g ∈ Gal F := Gal_anti h.sol.1 (Gal_sup_le_left hg)
  refine mem_Gal_sup.2 ⟨(h2 _ (mul_mem (mul_mem (inv_mem a1) g1) a1)).1 ?_,
    hE.conj a (Gal_sup_le_right hg)⟩
  rw [h1 _ (mul_mem (inv_mem a1) g1) _ a1, h1 _ (inv_mem a1) _ g1, h1.inv a1,
    (h2 g g1).2 (Gal_sup_le_left hg)]; simp
lemma Cyc.mem_iff (h : Cyc m F F' E₀ σ) {g : G} (hg : g ∈ Gal (F' ⊔ E₀)) {i j : Fin m}
    (e : (σ i)⁻¹ * g * σ j ∈ Gal (F' ⊔ E₀)) : i = j := by
  obtain ⟨ξ, h1, h2, h3⟩ := h.hom
  have a1 := fun i => Gal_sup_le_left (h.mem i)
  have g1 : g ∈ Gal F := Gal_anti h.sol.1 (Gal_sup_le_left hg)
  have := (h2 _ (mul_mem (mul_mem (inv_mem (a1 i)) g1) (a1 j))).2 (Gal_sup_le_left e)
  rw [h1 _ (mul_mem (inv_mem (a1 i)) g1) _ (a1 j), h1 _ (inv_mem (a1 i)) _ g1, h1.inv (a1 i),
    (h2 g g1).2 (Gal_sup_le_left hg), mul_one, inv_mul_eq_one, h3, h3] at this
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (Multiplicative.ofAdd.injective this)
  rw [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at this
  exact Fin.ext this
noncomputable def cj {A : Type} (σ : Fin m → G) (θ : G → A) : Fin m → G → A := fun j g => θ ((σ j)⁻¹ * g * σ j)

lemma IsInd.diag {A : Type} [CommRing A] {θ : G → Aˣ} {w : Rep m A} (h : Cyc m F F' E₀ σ)
    (hE : ImaginaryQuadratic E₀) (hw : IsInd (F ⊔ E₀) (F' ⊔ E₀) σ θ w) {g : G} (hg : g ∈ Gal (F' ⊔ E₀)) :
    w g = dg (cj σ θ) g := by
  ext i j
  rw [hw g (Gal_anti h.le hg), diagonalCharacters_val₂, Matrix.diagonal_apply]
  by_cases e : i = j
  · subst e; simp [h.conjugation₂ hE (h.mem i) hg, cj]
  · rw [if_neg e, if_neg fun c => e (h.mem_iff hg c)]

noncomputable def rc (θ : G → (Ol l)ˣ) : G → (kl l)ˣ :=
  fun g => Units.map (IsLocalRing.residue (Ol l)).toMonoidHom (θ g)
lemma IsInd.red {L M : Fld} {θ : G → (Ol l)ˣ} {w : Rep m (Ol l)} (hw : IsInd L M σ θ w) :
    IsInd L M σ (rc θ) (red w) := fun g hg i j => by
  show IsLocalRing.residue _ ((w g).val i j) = _
  rw [hw g hg]; split_ifs <;> simp [rc]
lemma IsInd.ext {A : Type} [CommRing A] {L M : Fld} {θ θ' : G → Aˣ} {w w' : Rep m A}
    (hw : IsInd L M σ θ w) (hw' : IsInd L M σ θ' w') (e : ∀ g ∈ Gal M, θ g = θ' g) :
    ∀ g ∈ Gal L, w g = w' g := fun g hg => by
  ext i j
  rw [hw g hg, hw' g hg]; split_ifs with c
  exacts [by rw [e _ c], rfl]
lemma IsHom.rc {H : Subgroup G} {θ : G → (Ol l)ˣ} (h : IsHom H θ) : IsHom H (rc θ) :=
  fun a ha b hb => by simp only [TensorProductLifting.rc, h a ha b hb, map_mul]

lemma cont_of_ker {H : Subgroup G} {θ : G → (Ol l)ˣ} (h : IsHom H θ) {N : Fld}
    (hN : FiniteDimensional ℚ N) (h1 : ∀ g ∈ H, g ∈ Gal N → θ g = 1) :
    ContinuousOn (fun g => ((θ g : Ol l) : Ql l)) H := fun x hx => by
  refine (continuousWithinAt_const (b := ((θ x : Ol l) : Ql l))).congr_of_eventuallyEq ?_ rfl
  have : {g | x⁻¹ * g ∈ Gal N} ∈ nhds x :=
    ((isOpen_Gal N).preimage (continuous_const.mul continuous_id)).mem_nhds (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with g a b
  have c := mul_mem (inv_mem hx) b
  have := h x hx _ c
  rw [mul_inv_cancel_left, h1 _ c a, mul_one] at this
  rw [this]

lemma big_normal {α : Type} (T : Finset α) (k : α → Fld) (hk : ∀ a ∈ T, FiniteDimensional ℚ (k a))
    {N : Fld} (hN : FiniteDimensional ℚ N) :
    ∃ N' : Fld, FiniteDimensional ℚ N' ∧ IsGaloisOverRat₂ N' ∧ N ≤ N' ∧ ∀ a ∈ T, k a ≤ N' := by
  classical
  induction T using Finset.induction_on with
  | empty => obtain ⟨N', a, b, c, -⟩ := exists_normal' hN; exact ⟨N', a, c, b, by simp⟩
  | insert x T _ ih =>
    obtain ⟨N₁, a, -, c, d⟩ := ih fun a h => hk a (by simp [h])
    obtain ⟨N', e, f, g, -⟩ := exists_normal' (fd_sup a (hk x (by simp)))
    refine ⟨N', e, g, c.trans (le_sup_left.trans f), fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    exacts [le_sup_right.trans f, (d y hy).trans (le_sup_left.trans f)]
end TensorProductLifting
end
section

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World GaloisComparison

namespace TensorProductLifting
variable {m l : ℕ} [Fact l.Prime] {F F' E₀ : Fld} {σ : Fin m → G} {W : World m} {X : Ext W}

def lam (m : ℕ) : Fin m → ℤ := fun j => m * (((m - 1) / 2 : ℕ) - j.val)

end TensorProductLifting
end
