import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.CosetCoefficients
section

namespace CellEstimates.MirabolicSeriesAndConstantTerms
open Matrix MeasureTheory Filter Topology

section alg
variable {n : ℕ} {R Af G X : Type} [CommRing R] [CommRing Af] [Group G] [AddCommGroup X]
  [Module ℂ X] {F : Type} [Field F] [Algebra F R] [Algebra F Af] (o : Obj n R Af G X)

lemma fstComponent_toA (a : GL (Fin (n + 1)) F) : cR (glAlgebraMap (R × Af) a) = glAlgebraMap R a := by ext; rfl
lemma sndComponent_toA (a : GL (Fin (n + 1)) F) : cf (glAlgebraMap (R × Af) a) = glAlgebraMap Af a := by ext; rfl
lemma fstComponent_mem_NN {a} (h : a ∈ NN (n + 1) (R × Af)) : cR a ∈ NN (n + 1) R := map_rowGrp _ h
lemma sndComponent_mem_NN {a} (h : a ∈ NN (n + 1) (R × Af)) : cf a ∈ NN (n + 1) Af := map_rowGrp _ h
lemma glAlgebraMap_mem_unitriangular {a} (h : a ∈ NN n F) : glAlgebraMap R a ∈ NN n R := map_rowGrp _ h
lemma df_mul (a b) : o.detAbsAwayFromPlaces (a * b) = o.detAbsAwayFromPlaces a * o.detAbsAwayFromPlaces b := by simp [Obj.detAbsAwayFromPlaces]
lemma df_eq_one_of_mem_unitriangular {a} (h : a ∈ NN (n + 1) Af) : o.detAbsAwayFromPlaces a = 1 := by simp [Obj.detAbsAwayFromPlaces, det_eq_one_of_mem_unitriangular h]
noncomputable def Obj.V (g : G) (ξ : X) (u : ℝ) (a : GL (Fin (n + 1)) (R × Af)) : ℂ :=
  o.w (o.m (cR a) * g) * ((o.detAbsAwayFromPlaces (cf a) ^ ex n : ℝ) : ℂ) * o.k (u * o.detAbsAwayFromPlaces (cf a)) *
    o.Lam (o.Pi (cf a) ξ)

lemma term_eq (a : GL (Fin (n + 1)) F) (g ξ u) : o.term F a g ξ u = o.V g ξ u (glAlgebraMap _ a) := by
  simp only [Obj.term, Obj.V, fstComponent_toA, sndComponent_toA]

lemma V_equiv
    (h1 : ∀ υ ∈ NN (n + 1) Af, ∀ ξ, o.Lam (o.Pi υ ξ) = unipotentGenericCharacter (fun x => o.ψ₀ (0, x)) υ * o.Lam ξ)
    (h2 : ∀ υ ∈ NN (n + 1) R, ∀ g, o.w (o.m υ * g) = unipotentGenericCharacter (fun x => o.ψ₀ (x, 0)) υ * o.w g)
    (g ξ u) : ∀ υ ∈ NN (n + 1) (R × Af), ∀ a, o.V g ξ u (υ * a) = unipotentGenericCharacter o.ψ₀ υ * o.V g ξ u a := by
  intro υ h a
  have e : unipotentGenericCharacter o.ψ₀ υ = unipotentGenericCharacter (fun x => o.ψ₀ (x, 0)) (cR υ) * unipotentGenericCharacter (fun x => o.ψ₀ (0, x)) (cf υ) := by
    unfold unipotentGenericCharacter
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ext <;> simp [cR, cf, Prod.fst_sum, Prod.snd_sum]
  simp only [Obj.V, map_mul, df_mul, df_eq_one_of_mem_unitriangular o (sndComponent_mem_NN h), one_mul, mul_assoc,
    Module.End.mul_apply, h1 _ (sndComponent_mem_NN h), h2 _ (fstComponent_mem_NN h), e]
  ring

end alg

lemma cont_lc {T X Z : Type} [TopologicalSpace T] [TopologicalSpace Z] {f : T → X → Z} {p : T → X}
    (hf : ∀ ξ, Continuous (f · ξ)) (hp : ∀ t, ∀ᶠ s in 𝓝 t, p s = p t) :
    Continuous fun t => f t (p t) :=
  continuous_iff_continuousAt.mpr fun t =>
    (hf (p t)).continuousAt.congr ((hp t).mono fun s hs => by simp only [hs])

end CellEstimates.MirabolicSeriesAndConstantTerms
end
