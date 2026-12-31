import GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.RealExponentField.Polynomials
import GaussianModel.RankTwo.Foundations.ValuedLimits.Ultraproduct

noncomputable section
namespace SteinbergRankThree.Gauss.Primes.Numbers
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Function
open Maass.Adic (Scalars)

variable {K F F' Ω : Lin} [Tensor K] [Tensor F] [Tensor F'] [Tensor Ω] {ι κ : Type} [Finite ι] [Finite κ]

structure Poly (K : Lin) (ι : Type) where
  {α : Type}
  [fintype : Fintype α]
  e : α → ℝ
  Y : K.Sub (α × ι)

attribute [instance] Poly.fintype

variable (j : SitedFieldEmbedding K F) (t : AddChar ℝ (Scalars F))

namespace Poly
variable (P Q : Poly K ι)

def val : F.Sub ι := value j t P.e P.Y

abbrev sup : Poly K ι := ⟨Sum.elim P.e Q.e, P.Y.map (push .inl) ⊔ Q.Y.map (push .inr)⟩

abbrev map (f : Mat ι κ) : Poly K κ := ⟨P.e, P.Y.map (each f)⟩

abbrev move (φ : Emb K K) (c : ℝ) : Poly K ι := ⟨(c * P.e ·), φ P.Y⟩

def of (e : ι → ℝ) (X : K.Sub ι) : Poly K ι := letI := Fintype.ofFinite ι; ⟨e, X.map apart⟩

@[simp] theorem val_sup : (P.sup Q).val j t = P.val j t ⊔ Q.val j t := by simp only [val, value_sup, value_push]; rfl

@[simp] theorem val_map (f : Mat ι κ) : (P.map f).val j t = (P.val j t).map f := value_each ..

@[simp] theorem val_perm (g) : (P.move (perm g) 1).val j t = perm g (P.val j t) := by
  have (c : Scalars F) : (perm g).onMap (Scalars.val c) = Scalars.val c := by
    simpa [Reduction.ValuationRanks.Valuations.smul_def] using Reduction.ValuationRanks.Valuations.perm_smul c (1 : F.Map Unit Unit) g
  simp [val, value, ev, this]

@[simp] theorem val_of (e) (X : K.Sub ι) : (of e X).val j t = (weigh fun a => Scalars.val (t (e a))).image (j X) :=
  letI := Fintype.ofFinite ι; value_apart ..

theorem val_const (X : K.Sub ι) : (of 0 X).val j t = j X := by ext; simp

end Poly

structure Rational : Prop extends Generic j t where
  dense {ι : Type} [Finite ι] : DenseRange (Poly.val (ι := ι) j t)

variable {j t}

namespace Rational
variable (h : Rational j t)
include h

theorem exists_point [Complete Ω] (b : ∀ {ι : Type} [Finite ι], Poly K ι → Ω.Sub ι)
    (rank : ∀ {ι : Type} [Finite ι] (P : Poly K ι), rk (b P) = rk (P.val j t)) (sup : ∀ {ι : Type} [Finite ι] (P Q : Poly K ι), b P ⊔ b Q ≤ b (P.sup Q))
    (map : ∀ {ι κ : Type} [Finite ι] [Finite κ] (P) (f : Mat ι κ), (b P).map f ≤ b (P.map f))
    (copy : ∀ {ι : Type} [Finite ι] (P : Poly K ι) (g), b (P.move (perm g) 1) = perm g (b P)) :
    ∃ z : Galois.Point F Ω, ∀ {ι : Type} [Finite ι] (P : Poly K ι), z (P.val j t) = b P := by
  have le {ι : Type} [Finite ι] (P Q : Poly K ι) : exc (b P) (b Q) ≤ exc (P.val j t) (Q.val j t) := by
    simpa [exc, rank] using rk_mono (sup P Q)
  have ex (ι : Type) [Finite ι] : ∃ z : F.Sub ι → Ω.Sub ι, Continuous z ∧ ∀ P : Poly K ι, z (P.val j t) = b P := by
    let := PseudoMetricSpace.induced (Poly.val (ι := ι) j t) inferInstance
    have u : UniformContinuous (b (ι := ι)) := (LipschitzWith.mk_one fun P Q => show _ ≤ dist (P.val j t) (Q.val j t) by
      simp only [dist_eq_excess_add_excess]; exact add_le_add (le ..) (le ..)).uniformContinuous
    exact ⟨_, (uniformContinuous_uniformly_extend ⟨rfl⟩ h.dense u).continuous, uniformly_extend_of_ind ⟨rfl⟩ h.dense u⟩
  choose z c e using ex
  have r {ι : Type} [Finite ι] (A) : rk (z ι A) = rk A := h.dense.induction_on A (isClosed_eq (by fun_prop) (by fun_prop)) (by simp [e, rank])
  have x {ι : Type} [Finite ι] : ∀ A B, exc (z ι A) (z ι B) ≤ exc A B := h.dense.induction_on₂ (isClosed_le (by fun_prop) (by fun_prop)) (by simp [e, le])
  have m {ι κ : Type} [Finite ι] [Finite κ] (f A) : (z ι A).map f ≤ z κ (A.map f) :=
    h.dense.induction_on A (isClosed_le (by fun_prop) (by fun_prop)) fun P => by rw [← P.val_map, e, e]; apply map
  exact ⟨⟨⟨⟨z _, rk_eq_card.1 (by simp [r]), rk_eq_zero.1 (by rw [r, rk_bot]), fun l => map_le_iff.1 <| (m ..).trans <|
    excess_eq_zero₂.1 (((x ..).trans_eq (excess_eq_zero₂.2 (map_le_iff.2 l))).antisymm (exc_nonneg ..))⟩, r⟩,
    fun g A => h.dense.induction_on A (isClosed_eq (by fun_prop) (by fun_prop)) fun P => by simp only [← P.val_perm, e, copy]⟩, e _⟩

end Rational
end SteinbergRankThree.Gauss.Primes.Numbers
