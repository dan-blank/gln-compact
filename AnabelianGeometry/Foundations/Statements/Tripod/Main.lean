import AnabelianGeometry.Foundations.Algebra.RamifiedWittVectors.Digits
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Statements
import AnabelianGeometry.Foundations.Valuations.OrderBounds.AtPoint

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots

variable {K : Type} [Field K] (p l : ℕ)
def Tri (k : Type) [Field k] : Set (HPlace k (RatFunc k)) :=
  {V | ¬ (V.1.valuation (RatFunc.X : RatFunc k) = 1 ∧ V.1.valuation ((RatFunc.X : RatFunc k) - 1) = 1)}
abbrev TT (K : Type) [Field K] : Type := twT (kF (K := K) p) (RatFunc (kF (K := K) p)) (HE.Cl (RatFunc (kF (K := K) p))) l (Tri (kF (K := K) p))
def IsOpenUnramifiedTowerMap (om : HE.GK K →* RingAut (TT p l K)) (S : Set (ValuationSubring K)) : Prop := (∀ t : TT p l K, IsOpen {g : HE.GK K | om g t = t}) ∧
  (∀ g, om g (algebraMap (RatFunc (kF (K := K) p)) _ RatFunc.X) = algebraMap (RatFunc (kF (K := K) p)) _ RatFunc.X) ∧
  (∀ (g : HE.GK K) (c c' : kF (K := K) p), g (c : HE.Cl K) = (c' : HE.Cl K) →
    om g (algebraMap (RatFunc (kF (K := K) p)) _ (RatFunc.C c)) = algebraMap (RatFunc (kF (K := K) p)) _ (RatFunc.C c')) ∧
  (∃ T : Finset (TT p l K), ∀ σ : TT p l K ≃ₐ[RatFunc (kF (K := K) p)] TT p l K, (∀ t ∈ T, σ t = t) → ∃ g : HE.GK K, ∀ t, om g t = σ t) ∧
  S.Finite ∧ ∀ w : ValuationSubring (HE.Cl K), HE.below w ∉ S → ∀ g, HE.InertAt g w → om g = 1
def TripodMainTheorem : Prop := ∀ p l : ℕ, p.Prime → l.Prime → p ≠ l → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
  IsFunField ka K → ∀ (om : HE.GK K →* RingAut (TT p l K)) (S : Set (ValuationSubring K)), IsOpenUnramifiedTowerMap p l om S →
    ∃ pi : TT p l K →+* HE.Cl K, ∀ (g : HE.GK K) (t : TT p l K), pi (om g t) = g (pi t)
variable [Fact p.Prime] [Fact l.Prime] [CharP K p]
def Gd (F : IntermediateField K (HE.Cl K)) (S : Set (ValuationSubring F)) (w : ValuationSubring (HE.Cl K)) : Prop :=
  w ≠ ⊤ ∧ w.comap (algebraMap F (HE.Cl K)) ∉ S
def Sys {L : Type} [Field L] [Algebra ℚ_[l] L] [TopologicalSpace L] (j : L →ₐ[ℚ_[l]] EllAdicAlgClosure l) (F : IntermediateField K (HE.Cl K))
    (S : Set (ValuationSubring F)) (W : F.fixingSubgroup →* Matrix.GeneralLinearGroup (Fin 2) L) : Prop := (∀ i k, Continuous fun g => (W g).val i k) ∧
  (∀ w, Gd F S w → ∀ g : F.fixingSubgroup, HE.InertAt g.1 w → W g = 1) ∧
  (∀ v : Fin 2 → EllAdicAlgClosure l, v ≠ 0 → ∃ g : F.fixingSubgroup, g.1 ∈ HE.barPart (K := K) p ⊤ ∧ ∀ c : EllAdicAlgClosure l, ((W g).val.map j).mulVec v ≠ c • v) ∧
  ∃ m : ℕ, 1 ≤ m ∧ ∀ w (g : F.fixingSubgroup) (n : ℕ), Gd F S w → HE.Fr p g.1 w n → j (W g).val.det ^ m = (p : EllAdicAlgClosure l) ^ (n * m)
def SubfieldWithFiniteConstants (T : Set (HE.Cl K)) (a : ℕ) : Subfield (HE.Cl K) := Subfield.closure (T ∪ {c | c ^ p ^ a = c})
variable (E : Polynomial ℤ) (a : ℕ)
def IsEmbeddingOverResidueMap (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) (Fd : Subfield (EllAdicAlgClosure l)) (em : EllAdicAlgClosure l → RamifiedWittVector p E (kF (K := K) p)) : Prop := em 1 = 1 ∧
  ∀ x : 𝒪, (x : EllAdicAlgClosure l) ∈ Fd → (em x = 0 → x = 0) ∧ pw p E _ ∣ em x - tc p E (r₀ x) ∧ fr p E _ a (em x) = em x ∧
    ∀ z : 𝒪, (z : EllAdicAlgClosure l) ∈ Fd → em ((x : EllAdicAlgClosure l) + z) = em x + em z ∧ em ((x : EllAdicAlgClosure l) * z) = em x * em z
variable {A : FrobeniusPsiRing} (ι : A.Γ →+* RamifiedWittVector p E (HE.Cl K))
def HasTracesAndDeterminantsAt {H : Subgroup (HE.GK K)} (F₁ : IntermediateField K (HE.Cl K)) (Φ : A.M) (w : ValuationSubring (HE.Cl K)) (τ δ : H → RamifiedWittVector p E (kF (K := K) p)) : Prop :=
  ∃ Φw : Matrix (Fin 2) (Fin 2) (RamifiedWittVector p E w), Φw.map (wm p E w.subtype) = Φ.map ι ∧ ∀ rs : w →+* kF (K := K) p,
    (∀ x : w, w.valuation ((x : HE.Cl K) - (rs x : HE.Cl K)) < 1) → ∀ (g : H) (n : ℕ), g.1 ∈ F₁.fixingSubgroup → HE.Fr p g.1 w (a * n) →
      (((List.range n).map fun i => Φw.map ((fr p E _ (a * i)).comp (wm p E rs))).prod).trace = τ g ∧
      (((List.range n).map fun i => Φw.map ((fr p E _ (a * i)).comp (wm p E rs))).prod).det = δ g
def IsOverconvergentRational (y : HE.Cl K) (Y : Finset (kF (K := K) p)) (C : ℕ) (x : A.Γ) : Prop := ∀ κ : ℕ, ∃ f : Polynomial (RamifiedWittVector p E (kF (K := K) p)),
  f.map (fr p E _ a) = f ∧ f.natDegree ≤ C * (κ + 1) * (Y.card + 2) ∧ pw p E _ ^ κ ∣
    ι x * (tc p E y * ∏ c ∈ Y, (tc p E y - tc p E (c : HE.Cl K))) ^ (C * (κ + 1)) - f.eval₂ (wm p E (kF (K := K) p).subtype) (tc p E y)
def Off (y : HE.Cl K) (Y : Finset (kF (K := K) p)) (w : ValuationSubring (HE.Cl K)) : Prop :=
  w ≠ ⊤ ∧ w.valuation y = 1 ∧ ∀ c ∈ Y, w.valuation (y - (c : HE.Cl K)) = 1
def IsFiniteEtaleModel (y : HE.Cl K) (Y : Finset (kF (K := K) p)) (C : ℕ) {r : ℕ} (m : Fin r → A.Γ) : Prop := (∀ c ∈ Y, c ^ (p ^ a - 1) = 1) ∧
  (∀ x : A.Γ, ∃! c : Fin r → A.Γ, (∀ i, ι (c i) ∈ TeichmullerGeneratedSubring p E (SubfieldWithFiniteConstants p {y} a) y) ∧ x = ∑ i, c i * m i) ∧ (∀ w, Off p y Y w → ∀ i, m i ∈ DigitsInValuationSubring p E ι w) ∧
  ∃ (γ : Fin r → Fin r → Fin r → A.Γ) (ε : Fin r → A.Γ) (α : Fin r → Fin r → A.Γ) (δ : A.Γ), (∀ i k t, IsOverconvergentRational p E a ι y Y C (γ i k t)) ∧
    (∀ i, IsOverconvergentRational p E a ι y Y C (ε i)) ∧ (∀ i k, IsOverconvergentRational p E a ι y Y C (α i k)) ∧ IsOverconvergentRational p E a ι y Y C δ ∧ (∀ i k, m i * m k = ∑ t, γ i k t * m t) ∧
    (1 : A.Γ) = ∑ i, ε i * m i ∧ (∀ k, m k = ∑ i, α i k * A.φ (m i)) ∧ (Matrix.of fun i k => ∑ t, ∑ u, γ i k t * γ t u u).det * δ = 1
end AffineCurveCorrespondences
end G
end PadicSections
