import Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.HarrisTrick
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.SupportTransport
import Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalNonvanishing
import Functoriality.SmallRank.Assembly.AutomorphicComparison.Assembly

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes)

noncomputable section
namespace AutomorphyLifting.X
namespace HarrisStepWeightArithmetic
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem

lemma sz_card {n : ℕ} (β : SymplecticTransfer.Blocks n) (i : Fin β.r) : AutomorphicTensorProduct.sz β i = Fintype.card (β.B i) := by
  rw [Fintype.card_subtype]
  simp only [AutomorphicTensorProduct.sz, Fin.val_inj]

lemma blocks_ex {n s : ℕ} (d : Fin s → ℕ) (pos : ∀ j, 0 < d j) (sum : ∑ j, d j = n) :
    ∃ β : SymplecticTransfer.Blocks n, ∃ hr : β.r = s, ∀ j : Fin s, AutomorphicTensorProduct.sz β j = d j := by
  obtain ⟨⟨r, blk, mo, su⟩, a, e, c, m⟩ := AutomorphicComparison.exists_blocks (n := n) (Finset.univ.val : Multiset (Fin s)) d
    (fun i => -(i : ℝ)) (fun i _ => pos i) sum
  simp only at a e c m
  rw [AutomorphicComparison.sum_sing] at e
  have nd : (Finset.univ.val.map a).Nodup := e ▸ Finset.univ.nodup
  have inj : Function.Injective a := fun x y h =>
    Multiset.inj_on_of_nodup_map nd x (Finset.mem_univ x) y (Finset.mem_univ y) h
  have sj : Function.Surjective a := fun y => by
    have : y ∈ Finset.univ.val.map a := e ▸ Finset.mem_univ y
    obtain ⟨x, -, h⟩ := Multiset.mem_map.1 this
    exact ⟨x, h⟩
  have hr : r = s := by simpa using Fintype.card_congr (Equiv.ofBijective a ⟨inj, sj⟩)
  subst hr
  have sm : StrictMono a := by
    refine Monotone.strictMono_of_injective (fun x y h => ?_) inj
    have := m h
    simp only [neg_le_neg_iff] at this
    exact_mod_cast this
  have ai : a = id := (StrictMono.range_inj sm strictMono_id).1 (by simp [sj.range_eq])
  refine ⟨⟨r, blk, mo, su⟩, rfl, fun j => ?_⟩
  rw [sz_card ⟨r, blk, mo, su⟩ j, c j, ai]
  rfl

end HarrisStepWeightArithmetic
end AutomorphyLifting.X
