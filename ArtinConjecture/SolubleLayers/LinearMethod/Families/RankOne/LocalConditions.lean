import ArtinConjecture.SolubleLayers.LinearMethod.Families.RankOne.UniversalEdge
import ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.LimitForms
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.Defs
import ArtinConjecture.SolubleLayers.LinearMethod.Families.Scalars.Sharpness
import ArtinConjecture.SolubleLayers.LinearMethod.Characters.Halves
import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeFormExistence
import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Divisor.StandardFrames
import ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.AnalyticCoordinates
noncomputable section
namespace ArtinSoluble.L.Fam
open C CharacterCase
variable {p : ℕ} [hp : Fact p.Prime] (B : Base p) (K : LimitField p) [B.Over K.toSubgroup] (𝒞 : Coef p)

structure RankOneConditions : Type 1 where
  Fr : ∀ v : B.PrimesAboveP K, Blk.Frame v.K
  D : ∀ v, Blk.Bd (Fr v)
  j : Blk.Unr p →+* 𝒞.WW
  coe_j : ∀ a, (j a : Ultra ℂ_[p]) = algebraMap ℂ_[p] _ (a : PadicAlgCl p)
  H : ∀ v (G : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (π : K.toSubgroup →ₜ* G) [B.HasEll π], Halves (D v) (B.edge π) (π.comp (B.loc K v.emb)) j
  map_c : ∀ v (G G' : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G']
    π π' [B.HasEll π] [B.HasEll π'] φ (h : (B.edge π).IsHom (B.edge π') φ), (∀ g, φ (π g) = π' g) →
    ∀ σ s, Edge.map h (.id _) ((H v G π).c σ s) = (H v G' π').c σ s
  e : ∀ t, Fin (K.toSubgroup.index / 2) ≃ Σ v : B.PrimesAboveP K, cmType v.K t

namespace RankOneConditions
variable {G G' : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G']

theorem card (t) : Fintype.card (Σ v : B.PrimesAboveP K, cmType v.K t) = K.toSubgroup.index / 2 := by
  obtain ⟨e, -⟩ := B.exists_embEquiv K
  rw [Subgroup.index, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_sigma]
  refine (Nat.div_eq_of_eq_mul_left two_pos ?_).symm
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  have : Fintype.card (Emb p v.K) = ∑ t, (cmType v.K t).card := Finset.card_eq_sum_card_fiberwise (f := side) fun _ _ => Finset.mem_univ _
  simp [this, Multivectors.AnalyticCoordinates.card_cmType, mul_comm]

variable {K} (π : K.toSubgroup →ₜ* G) [B.HasEll π]

theorem isLocal [IsIso B] (g) : Blk.IsLocal (B.edge π) (onUnits (π.comp (B.loc K g))) := ⟨B.sign g, fun u h =>
  have : IsUltrametricDist (B.fld K g) := .of_normedAlgebra ℚ_[p]
  have h := Pow.norm_of_sub_one h
  ⟨(Scal.site B π g).mem u h, (Scal.ell_comp B _ _ u h).trans (by simp [Vec.logNorm, Units.smul_def])⟩⟩

theorem exists_root (mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1) (g) : ∃ ζ : B.fld K g, IsPrimitiveRoot ζ p := by
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) p
  refine ⟨⟨ζ, fun s => ?_⟩, IsPrimitiveRoot.coe_submonoidClass_iff.1 h⟩
  obtain ⟨c, e⟩ := mu (B.dec g s) s.2
  rw [B.eps_dec, sub_eq_iff_eq_add] at e
  refine (cyclotomicCharacter.spec p (n := 1) s.1.toRingEquiv ζ (by simpa using h.1)).trans ?_
  have : Fact (1 < p ^ 1) := ⟨by simpa using hp.out.one_lt⟩
  rw [e, map_add, map_mul, map_natCast, (ZMod.natCast_eq_zero_iff p _).2 (pow_one p).dvd, zero_mul, zero_add, map_one, ZMod.val_one, pow_one]

variable {S T : Set (Place p)} [hS : Fact (IsLevel K.toSubgroup S)] [Fact (IsLevel K.toSubgroup T)]

instance : IsFiniteZpModule p (Cl K.toSubgroup S) :=
  ⟨Fact.out, inferInstance, inferInstance, inferInstance, fun U g => (Cl.exists_pow_mem U).imp fun _ e => e g,
    (Cl.fg hS.1.1).imp fun _ e => dense_iff_closure_eq.2 (congrArg SetLike.coe e)⟩

theorem isRep (A : Type) [CommRing A] [CA.IsCNL A] [PComplete p A] {s : K.toSubgroup →* ℤˣ} (c : Continuous s) (un : Z.UnrOut S s) :
    (MatRep.ofChar ((Units.map (Int.castRingHom _).toMonoidHom).comp s * universalChar A K.toSubgroup S)).IsRep (Iwasawa A (Cl K.toSubgroup S)) S := by
  have : CA.IsCNL (Iwasawa A (Cl K.toSubgroup S)) := {}
  convert (isRep_universalChar A hS.1).twist (χ := (Units.map (Int.castRingHom (Iwasawa A (Cl K.toSubgroup S))).toMonoidHom).comp s)
    (.of_isLocallyConstant (((IsLocallyConstant.iff_continuous _).2 c).comp fun u => ((u : ℤ) : Iwasawa A (Cl K.toSubgroup S))))
    fun g ⟨w, hw, hg⟩ => by simp [un w hw g hg] using 1
  exact MonoidHom.ext fun _ => Matrix.ext fun _ _ => by simp

variable {B 𝒞} (Y : RankOneConditions B K 𝒞)

def cond (t : Bool) (i : Fin (K.toSubgroup.index / 2)) : 𝔾 p →₀ (B.edge π).𝔸 𝒞.WW :=
  ((Y.H (Y.e (!t) i).1 G π).c (Y.e (!t) i).2.1).mapDomain fun s => B.dec (Y.e (!t) i).1.emb s.1

variable {π}

end RankOneConditions
end ArtinSoluble.L.Fam
