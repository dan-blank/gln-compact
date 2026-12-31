import GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Defs
import GaussianModel.MaassForms.Variety.Hull.Basic
import GaussianModel.Foundations.Sites.Packing

noncomputable section
namespace SteinbergRankThree.Gauss.Sections
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {F : Lin} [Tensor F] [Complete F] {k : SubField F} {ι κ : Type} [Finite ι] [Finite κ] {Λ u δ : ℝ} {R : Set Site}

theorem rawHull_pack {Φ : F.Sub (ι ⊕ Unit)} {N A : F.Sub ι} (p : IsPacking Φ) (m : k Φ) (n : k N) (i : Indep N Φ) (j : Indep A Φ) (l : 0 ≤ Λ) :
    rawHull k Λ N A = Nat.card ι * rawHull k Λ (pack Φ N) (pack Φ A) := by
  have := p.nonempty
  have c : (0 : ℝ) < Nat.card ι := by simpa using Nat.card_pos
  refine le_antisymm ?_ ?_
  · have h := isMinimiser (k.pack m n) l (pack Φ A)
    generalize minimiser k Λ (pack Φ N) _ = K at h
    have le (X Y : F.Sub ι) : exc (pack (packAlong ι Φ) (X.left ι)) (pack (packAlong ι Φ) (Y.left ι)) ≤ Nat.card ι * exc X Y := by
      rw [← (p.along ι).exc_unpack_unpack, (p.along ι).unpack_pack, (p.along ι).unpack_pack]
      exact (excess_inf_inf ..).trans (by simp [exc, ← left_sup, mul_sub])
    have a := le (unpack Φ (pack Φ N)) (unpack Φ K); have b := le (unpack Φ K) (unpack Φ (pack Φ A))
    have e {X : F.Sub ι} (i : Indep X Φ) : pack (packAlong ι Φ) ((unpack Φ (pack Φ X)).left ι) = X := by
      conv_rhs => rw [← p.pack_left i, ← (p.along ι).pack_inf_base]
      rw [p.packs.unpack_pack]; congr 1; ext; simp [forall_and]; tauto
    rw [p.packs.exc_unpack_unpack] at a b; rw [e i] at a; rw [e j] at b
    grw [rawHull_le l (k.pack (k.packAlong m) (k.left (k.unpack m h.mem))), a, b, h.eq]; linarith
  · have h := isMinimiser n l A; have x := indep_minimiser (k := k) l i j
    grw [rawHull_le l (k.pack m h.mem), p.excess_pack_eq_div_card i x, p.excess_pack_eq_div_card x j, h.eq]; exact le_of_eq (by field_simp)

end SteinbergRankThree.Gauss.Sections
