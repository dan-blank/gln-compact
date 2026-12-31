import ArtinConjecture.AllFieldsProofs.Statements.MainTheorem.Defs
import ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WeightsAndLevels
import ArtinConjecture.AllFieldsProofs.GaloisRepresentations.BalancedRepresentations.EigenvalueProductClosed
import Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
set_option autoImplicit false
open Filter NumberField Matrix
open scoped Pointwise
noncomputable section
namespace ArtinAllFieldsLemmas.ChebotarevEigenvalueProducts
open DworkFamily.St ArtinAllFieldsProofs.Top

lemma exists_prime_mem {R : Type*} [CommRing R] (I : Ideal R) [I.IsPrime] [Finite (R ⧸ I)] :
    ∃ q : ℕ, q.Prime ∧ (q : R) ∈ I := by
  obtain ⟨q, hq⟩ := CharP.exists (R ⧸ I)
  exact ⟨q, CharP.char_is_prime (R ⧸ I) q, Ideal.Quotient.eq_zero_iff_mem.1 (by simp)⟩

lemma dense {k : Fld} (fd : FiniteDimensional ℚ k) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    {Z : Set (Gal k)} (hZ : IsClosed Z)
    (e : ∀ P : Ideal Zb, P.IsMaximal → (∀ p ∈ B, (p : Zb) ∉ P) → ∀ φ : Gal k, IsFrob k P φ → φ⁻¹ ∈ Z) (g : Gal k) :
    g ∈ Z := by
  by_contra ne
  have o : Subtype.val '' Zᶜ ∈ nhds (g : AbsGaloisRat) :=
    ((CharactersWithLocalConditions.isOpen_Gal k).isOpenMap_subtype_val _ hZ.isOpen_compl).mem_nhds ⟨g, ne, rfl⟩
  have c : ContinuousAt (fun x : AbsGaloisRat => x * g) 1 := by fun_prop
  obtain ⟨L, hL, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 (c.tendsto (by rwa [one_mul]))
  obtain ⟨M, c1, c2, c3, -⟩ := AutomorphyLiftingStatement.exists_normal' (AutomorphyLiftingStatement.fd_sup fd hL)
  obtain ⟨P, p1, p2, -, φ, p3, p4⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ k M c1 (c3.over (le_sup_left.trans c2))
    g⁻¹ (inv_mem g.2) B hB
  obtain ⟨x, hx, ex⟩ := hs (CharactersWithLocalConditions.Gal_anti (le_sup_right.trans c2) p4)
  simp only [inv_mul_cancel_right] at ex
  exact hx (by convert e P p1 p2 ⟨φ, p3.1⟩ p3; exact Subtype.ext ex)

end ArtinAllFieldsLemmas.ChebotarevEigenvalueProducts
