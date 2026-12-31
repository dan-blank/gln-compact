import Mathlib
import AnabelianGeometry.Foundations.LFunctions.LPolynomialDegree.PlaceOrbits
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.ConstantFunctions
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch

noncomputable section

namespace PadicSections
namespace G
namespace EffectiveDivisorSum

open B V Function FrobeniusOrbitSums KummerReductionSourceData HE

attribute [local instance] Classical.propDecidable

variable {k K : Type} [Field k] [Field K] [Algebra k K] {F : Type} [Field F]
  [Algebra (AlgebraicClosure k) F] (ι : K →+* F) (S : Set (ValuationSubring K))
  (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F)

def PlaceOrbitRel : Off (k := k) ι S → Off (k := k) ι S → Prop :=
  fun V W => ∃ i : ℕ, (B.HPlace.push s)^[i] V.1 = W.1

def mkO (V : Off (k := k) ι S) : Orb (k := k) ι S s := Quot.mk _ V

variable {ι S s}
variable (hper : ∀ V : HPlace (AlgebraicClosure k) F, V ∈ periodicPts (HPlace.push s))
include hper

theorem orbitRel_Rr_equivalence : Equivalence (PlaceOrbitRel ι S s) := by
  refine ⟨fun V => ⟨0, rfl⟩, ?_, ?_⟩
  · rintro V W ⟨i, hi⟩
    obtain ⟨p, hp, hpV⟩ := hper V.1
    refine ⟨(p - 1) * i, ?_⟩
    rw [← hi, ← iterate_add_apply, show (p - 1) * i + i = p * i by
      rcases p with _ | p
      · omega
      · simp [Nat.succ_sub_one, Nat.succ_mul]]
    exact (hpV.mul_const i).eq
  · rintro U V W ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨j + i, by rw [iterate_add_apply, hi, hj]⟩

theorem mk_eq_iff (V W : Off (k := k) ι S) :
    mkO ι S s V = mkO ι S s W ↔ PlaceOrbitRel ι S s V W :=
  ⟨fun h => ((orbitRel_Rr_equivalence hper).eqvGen_iff).1 (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

def placeOrbitFinset (V : HPlace (AlgebraicClosure k) F) : Finset (HPlace (AlgebraicClosure k) F) :=
  (Finset.range (minimalPeriod (HPlace.push s) V)).image fun i => (HPlace.push s)^[i] V

omit hper in
theorem mem_placeOrbitFinset_of_iterate {V W : HPlace (AlgebraicClosure k) F}
    (h : ∃ i, (HPlace.push s)^[i] V = W) (hV : V ∈ periodicPts (HPlace.push s)) :
    W ∈ placeOrbitFinset (s := s) V := by
  obtain ⟨i, rfl⟩ := h
  rw [placeOrbitFinset, Finset.mem_image]
  exact ⟨i % minimalPeriod (HPlace.push s) V, Finset.mem_range.2
    (Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts hV)), iterate_mod_minimalPeriod_eq⟩

theorem mem_placeOrbitFinset {V W : HPlace (AlgebraicClosure k) F} :
    W ∈ placeOrbitFinset (s := s) V ↔ ∃ i, (HPlace.push s)^[i] V = W := by
  constructor
  · intro h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    exact ⟨i, rfl⟩
  · intro h; exact mem_placeOrbitFinset_of_iterate h (hper V)

variable (ι S s) in
def orbDiv (O : Orb (k := k) ι S s) : HDiv (AlgebraicClosure k) F :=
  ∑ W ∈ placeOrbitFinset (s := s) (Quot.out O).1, Finsupp.single W 1

omit hper in
theorem orbDiv_apply (O : Orb (k := k) ι S s) (W : HPlace (AlgebraicClosure k) F) :
    orbDiv ι S s O W = if W ∈ placeOrbitFinset (s := s) (Quot.out O).1 then 1 else 0 := by
  rw [orbDiv, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']

variable (ι S s) in
def Phi (D : Orb (k := k) ι S s →₀ ℕ) : HDiv (AlgebraicClosure k) F :=
  D.sum fun O e => (e : ℤ) • orbDiv ι S s O

theorem inOrb_iff (W : HPlace (AlgebraicClosure k) F) (hW : W.1.comap ι ∉ S)
    (O : Orb (k := k) ι S s) :
    W ∈ placeOrbitFinset (s := s) (Quot.out O).1 ↔ O = mkO ι S s ⟨W, hW⟩ := by
  rw [mem_placeOrbitFinset hper]
  constructor
  · intro h
    have h1 : mkO ι S s (Quot.out O) = mkO ι S s ⟨W, hW⟩ := (mk_eq_iff hper _ _).2 h
    exact (Quot.out_eq O).symm.trans h1
  · intro h
    have h1 : mkO ι S s (Quot.out O) = mkO ι S s ⟨W, hW⟩ :=
      (Quot.out_eq O).trans h
    exact (mk_eq_iff hper _ _).1 h1

omit hper in
theorem phi_apply (D : Orb (k := k) ι S s →₀ ℕ) (W : HPlace (AlgebraicClosure k) F) :
    Phi ι S s D W = D.sum fun O e => (e : ℤ) * orbDiv ι S s O W := by
  rw [Phi, Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.sum]
  simp only [Finsupp.smul_apply, smul_eq_mul]

theorem phi_off (D : Orb (k := k) ι S s →₀ ℕ) (W : HPlace (AlgebraicClosure k) F)
    (hW : W.1.comap ι ∉ S) : Phi ι S s D W = D (mkO ι S s ⟨W, hW⟩) := by
  rw [phi_apply, Finsupp.sum]
  refine (Finset.sum_eq_single (mkO ι S s ⟨W, hW⟩) ?_ ?_).trans ?_
  · intro O _ hO
    rw [orbDiv_apply, if_neg (fun h => hO ((inOrb_iff hper W hW O).1 h)), mul_zero]
  · intro h
    rw [Finsupp.notMem_support_iff.1 h]; simp
  · rw [orbDiv_apply, if_pos ((inOrb_iff hper W hW _).2 rfl), mul_one]

variable (hcom : ∀ V : HPlace (AlgebraicClosure k) F, (HPlace.push s V).1.comap ι = V.1.comap ι)
include hcom

omit hcom in
theorem phi_inj {D D' : Orb (k := k) ι S s →₀ ℕ} (h : Phi ι S s D = Phi ι S s D') : D = D' := by
  ext O
  have h1 := congrArg (fun Δ => Δ (Quot.out O).1) h
  rw [phi_off hper D _ (Quot.out O).2, phi_off hper D' _ (Quot.out O).2] at h1
  have e : mkO ι S s ⟨(Quot.out O).1, (Quot.out O).2⟩ = O := Quot.out_eq O
  rw [e] at h1
  exact_mod_cast h1

end EffectiveDivisorSum
end G
end PadicSections
