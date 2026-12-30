module
public import AbcConjecture.NumberFields.Vojta.Taylor.TaylorExpansion

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Taylor
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.V.Types
open AbcNumberFields.SharpDiscriminant.Core (Model Eqn)

namespace ClassTaylor
open TaylorExpansion

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : Model γ s Φ B)

theorem isPoint_map {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S} {T : Fin s → S} {Θ : S}
    {v : Φ → S} (h : IsPoint 𝓜 c T Θ v) :
    IsPoint 𝓜 (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, evalAt (fun g => f (c g)) (fun i => f (T i)) P = f (evalAt c T P) := fun P => by
    rw [evalAt, evalAt, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, evalRoot (fun g => f (c g)) (fun i => f (T i)) (f Θ) a = f (evalRoot c T Θ a) := fun a => by
    rw [evalRoot, evalRoot, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero], fun g => by rw [e1, e2, ← map_mul, h3]⟩

theorem satisfies_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → R} (h : Satisfies I c) : Satisfies I fun g => f (c g) := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _


end Main

section Trunc
variable (p : ℕ) [Fact p.Prime]

theorem ev_uni_map {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ} (Q : O K dep) :
    ev K dep (uni p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (uni p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [ev_X, WittTaylor.uni_coeff (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

theorem ev_map_C {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ} (z : Pt p ι S)
    (Q : O K dep) : ev K dep (Pt.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (map_ev (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable (S : Type) [CommRing S] (s n t : ℕ)

def truncIdeal : Ideal (O S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ deg p 1 J})

abbrev TruncRing : Type := O S (fun _ : Fin s => n) ⧸ truncIdeal p S s n t

def truncPoint : Pt p (Fin s) (TruncRing p S s n t) := Pt.map (Ideal.Quotient.mk _) (uni p _ S)

def truncMap : WittVector p S →+* WittVector p (TruncRing p S s n t) := WittVector.map (algebraMap S _)

variable {p S s n t}

theorem ev_truncPoint {K : Type} [CommRing K] [Algebra K S] (Q : O K fun _ : Fin s => n) :
    ev K _ (truncPoint p S s n t) Q = Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← ev_uni_map p]
  exact (map_ev (Ideal.Quotient.mkₐ K (truncIdeal p S s n t)) (uni p _ S) Q).symm

theorem mk_C (x : S) : Ideal.Quotient.mk (truncIdeal p S s n t) (C x) = algebraMap S (TruncRing p S s n t) x := rfl

theorem coeff_eq_of_mk_eq {P P' : O S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (truncIdeal p S s n t) P = Ideal.Quotient.mk _ P') {J : Mon fun _ : Fin s => n}
    (hJ : deg p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, truncIdeal, mem_ideal_span_monomial_image] at h
  by_contra hne
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 hne)
  have : deg p 1 J' ≤ deg p 1 J := by
    rw [← add_tsub_cancel_of_le hle, deg_add]
    exact le_add_of_nonneg_right (deg_nonneg (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ deg p 1 J' := hJ'
  linarith
end Trunc

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : Model γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {n t : ℕ}
variable {K : Type} [CommRing K] [Algebra K S] (κ : Class Φ B s)

def deformFactor {A : Type} [CommRing A] [Algebra K A] (ρ : Pt p Φ (O (O K fun _ : Φ => n) fun _ : Fin s => n))
    (w : Pt p Φ A) (ε : Pt p (Fin s) A) : Pt p Φ A := fun f =>
  1 + WittVector.map (eval₂Hom (ev K _ w).toRingHom fun x : Var (fun _ : Fin s => n) => (ε x.1.1).coeff x.1.2) (ρ f)

end Main

end ClassTaylor

end AbcNumberFields.V.Taylor
