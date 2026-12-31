import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteAndInfinitePlaces
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.LocalCharacters
import Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
section
open scoped Classical
open NumberField Filter Complex Polynomial IsDedekindDomain
open AutomorphicRepresentationsGL (Cusp Hecke)
noncomputable section
namespace TotallyRealModularity.ModularityStatementComparison
variable {F : Type} [Field F] [NumberField F]

def sg (v : Pl F) : v.adicCompletion F →ₙ+* FiniteAdeleRing (𝓞 F) F where
  toFun x := RestrictedProduct.single (fun w : Pl F => w.adicCompletionIntegers F) v x
  map_zero' := RestrictedProduct.single_zero ..
  map_add' x y := RestrictedProduct.single_add ..
  map_mul' x y := by
    refine Eq.trans ?_ (RestrictedProduct.single_mul ..); rw [RestrictedProduct.single_eq_same]

def kk (v : Pl F) : GL (Fin 2) (v.adicCompletion F) →* GL (Fin 2) (FiniteAdeleRing (𝓞 F) F) := GT.emb (sg v)

theorem jFin_eq (v : Pl F) (k : GL (Fin 2) (v.adicCompletion F)) : GT.jFin v k = TotallyRealEllipticStatement.jAf (kk v k) := by
  refine Units.ext ?_
  show (1 : Matrix (Fin 2) (Fin 2) (GT.Ad F)) + (k.val - 1).map _ =
    1 + (((1 : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F)) + (k.val - 1).map (sg v)) - 1).map _
  rw [add_sub_cancel_left]
  rfl

theorem continuous_kk (v : Pl F) : Continuous (kk v) :=
  Continuous.units_map _ (continuous_const.add ((continuous_id.sub continuous_const).matrix_map
    (RamanujanSelberg.FiniteInfinitePlaceEmbedding.single_cont v)))

variable {φ ψ : GT.G F → ℂ}

theorem vieta (t : ℂ) : ∃ r r' : ℂ, (X ^ 2 - C t * X + 1 : ℂ[X]).roots = {r, r'} ∧ r + r' = t ∧ r * r' = 1 := by
  set f : ℂ[X] := X ^ 2 - C t * X + 1 with hf
  have hd : f.natDegree = 2 := by rw [hf]; compute_degree!
  have hm : f.Monic := by rw [hf]; monicity!
  have hsp : f.Splits := IsAlgClosed.splits f
  have hcard : Multiset.card f.roots = 2 := by rw [← hsp.natDegree_eq_card_roots, hd]
  obtain ⟨r, r', e⟩ := Multiset.card_eq_two.1 hcard
  have hp : f = (X - C r) * (X - C r') := by
    have := hsp.eq_prod_roots_of_monic hm
    rw [e] at this
    simpa using this
  have hp' : (X ^ 2 - C t * X + 1 : ℂ[X]) = X ^ 2 - C (r + r') * X + C (r * r') := by
    rw [← hf, hp]; simp only [C_add, C_mul]; ring
  refine ⟨r, r', e, ?_, ?_⟩
  · have := congrArg (fun p : ℂ[X] => p.coeff 1) hp'
    simp [coeff_one, coeff_C] at this
    linear_combination this
  · have := congrArg (fun p : ℂ[X] => p.coeff 0) hp
    simpa [hf] using this.symm

theorem q_pos (v : Pl F) : 0 < q v := by
  have : Finite (𝓞 F ⧸ v.asIdeal) := inferInstance
  exact Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

end TotallyRealModularity.ModularityStatementComparison
end
end
section
open scoped Classical
open NumberField Filter Complex
open AutomorphicRepresentationsGL (Cusp Hecke HeckeM ms)
noncomputable section
namespace TotallyRealModularity.ModularityStatementComparison
variable {F : Type} [Field F] [NumberField F]

theorem hecke_one_loc_eq_one (v : Pl F) : (Hecke.one F).loc v = 1 := by
  have := Classical.epsilon_spec (p := fun c : (AdelicSymplecticBasics.Fv F v)ˣ →* ℂˣ => ∀ x, c x = (Hecke.one F).χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v x)) ⟨1, fun x => rfl⟩
  ext x; rw [Hecke.loc, this x]; rfl

end TotallyRealModularity.ModularityStatementComparison
end
end
