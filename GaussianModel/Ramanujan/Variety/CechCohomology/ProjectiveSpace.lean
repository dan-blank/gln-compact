import GaussianModel.Ramanujan.Variety.CechCohomology.PolynomialRing
import GaussianModel.Ramanujan.Variety.Constructions

noncomputable section
namespace RamanujanBound.Variety
open Function

section
variable (k : Type) [CommRing k] {σ ι : Type} [Finite σ] [Fintype ι] [DecidableEq ι] (b : σ → ι) {g : ι → ℤ} {i : ℕ} {n : ℤ}

namespace Shift
open MvPolynomial

def toricVariables {G : Type} [AddCommGroup G] [DecidableEq G] [IsAddTorsionFree G] (w : σ → G) (block : ι → Set σ) (d : (ι → ℤ) →+ G)
    (inj : Injective d) (hw : ∀ s, d (Pi.single (b s) 1) = w s) (hb : ∀ j, block j = b ⁻¹' {j}) : Variables (toric k w block) b :=
  have := Fintype.ofFinite σ
  have key {g} {a : MvPolynomial σ k} (h : a.IsWeightedHomogeneous w (d g)) {m} (hm : m ∈ a.support) (j) :
      g j = (∑ s, if j = b s then m s else 0 : ℕ) := by
    have : ∑ s, m s • Pi.single (b s) 1 = g := inj (by simp only [← h (mem_support_iff.1 hm), Finsupp.weight_eq_sum, map_sum, map_nsmul, hw])
    simp [← this, Pi.single_apply]
  { d
    x := MvPolynomial.X (R := k)
    mem s := (hw s).symm.subst (motive := IsWeightedHomogeneous w (MvPolynomial.X s : MvPolynomial σ k)) (isWeightedHomogeneous_X k w s)
    regular {T s} (a : MvPolynomial σ k) n h := mem_ideal_span_X_image.2 fun m hm => by
      obtain ⟨t, ht, e⟩ := (mem_ideal_span_X_image (x := MvPolynomial.X s * a)).1 h (.single s 1 + m) (by rwa [mem_support_iff, coeff_X_mul, ← mem_support_iff])
      exact ⟨t, ht, by simpa [(ne_of_mem_of_not_mem ht n).symm] using e⟩
    irr := Finset.prod_congr rfl fun j _ => by rw [hb]; rfl
    mem_span {g j} (a : MvPolynomial σ k) h n := mem_ideal_span_X_image.2 fun m hm => by
      rw [key h hm, Nat.cast_ne_zero] at n
      simpa [eq_comm (a := j)] using n
    neg n := eq_bot_iff.2 fun (a : MvPolynomial σ k) h => support_eq_empty.1 <| Finset.eq_empty_of_forall_notMem fun m hm => by
      rw [key h hm] at n; omega
    zero (a : MvPolynomial σ k) h := Submodule.mem_span_singleton.2 ⟨a.coeff 0, (C_eq_smul_one (σ := σ)).symm.trans <| .symm <|
      totalDegree_eq_zero_iff_eq_C.1 <| (totalDegree_eq_zero_iff σ a).2 fun m hm s => by
        have := (key (g := 0) (a := a) (by rwa [map_zero]) hm (b s)).symm
        simpa using Finset.sum_eq_zero_iff.1 (Nat.cast_eq_zero.1 this) s⟩
    one_notMem T h := by simpa using (mem_ideal_span_X_image (x := (1 : MvPolynomial σ k))).1 h 0 }

variable (σ) in
def spaceVariables : Variables (space k σ) fun _ : σ => () :=
  toricVariables k _ _ _ (Pi.evalAddMonoidHom _ ()) (fun _ _ e => funext fun _ => e) (fun _ => rfl) fun _ => by ext; simp

omit [Finite σ] in
theorem card_fibre (j : Unit) : Nat.card ((fun _ : σ => ()) ⁻¹' {j}) = Nat.card σ := Nat.card_congr (.subtypeUnivEquiv fun _ => rfl)

end Shift

variable (σ) in
theorem space_good [Nonempty σ] (h : -(Nat.card σ : ℤ) < n) : (space k σ).O.Good n :=
  have := Fintype.ofFinite σ
  (Shift.spaceVariables k σ).good (g := fun _ => n) fun _ => by rwa [Shift.card_fibre]

end

variable (k : Type) [Field k] {σ ι : Type} [Finite σ] [Fintype ι] [DecidableEq ι] (b : σ → ι)

theorem space_euler {r : ℕ} (h : Nat.card σ = r + 1) (n : ℤ) : (space k σ).O.euler n = Ring.choose (n + r) r :=
  have := Fintype.ofFinite σ
  ((Shift.spaceVariables k σ).euler (fun j => (Shift.card_fibre j).trans h) fun _ => n).trans (Fintype.prod_unique _)

end RamanujanBound.Variety
