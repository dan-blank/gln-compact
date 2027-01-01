import ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.GaloisCharacters
import ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.AutomorphicTwists
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂ Under auxiliaryObject₂)
open Z.K (cob)
open C.Rec (Pole M)
open Loc
open Fam (Source Coef)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {𝔰 : Source B} {K : IntermediateField ℚ Qb} [NumberField K] {f : Z.Form} {W : Basic}

variable [Algebra B.F₀ K] [IsScalarTower B.F₀ K Qb] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {X : Frame 𝔰.Q K 𝒦} {g : P → GQ} {χ : GQ → ℂ_[p]} {k : GQ → ℤ} {s : Bool}

theorem Frame.Along.isCrit (hX : X.Along g) (hW : 0 < W.κ) (hf : Fam.IsBasic B W f) (hG : f.G = K.fixingSubgroup) (h : Fam.HasWt B f.G χ k)
    (hk : Fam.Crit B W s k) : X.IsCrit s (𝔰.𝒱 W) (idelic K χ) f (Fam.twist B f χ) := by
  have h' : Fam.HasWt B K.fixingSubgroup χ k := hG ▸ h
  choose a ha using fun v σ => (CentralCharacterReciprocity.exists_aut K Qb.toC (X.emb ⟨v, σ⟩) (Subsingleton.elim ..)).imp fun _ e => hX.wt_eq h' e
  have tw := Fam.Aut.isTwist h
  have w := hasWts_of_isBasic (𝔰 := 𝔰) hW hf hG
  have := X.totallyComplex
  refine ⟨fun v => (isAlg_of_wt fun σ => (ha v σ).1).1, fun v σ i => ?_, w, ⟨tw.field.trans hG, (Fam.twist_N hf.le_E h).trans hf.rank, fun b => ?_⟩, ?_⟩
  · rw [integerWeights_eq_of_wt_eq (ha v σ).1, ← (ha v σ).2]
    exact Fam.Aut.critical hf h hk (a v σ) _ (by rw [Fam.twist_wt hf.le_E h, w.2.2]; exact Finset.mem_image_of_mem _ (by simp))
  · rw [Fam.twist_wt hf.le_E h, w.2.2, Finset.image_image]
    exact Finset.image_congr fun i _ => congrArg (_ + ·) (integerWeights_eq_of_wt_eq (hX.wt_eq h' (a := b) fun x => by rw [Sigma.eta, Equiv.apply_symm_apply]; rfl).1).symm
  obtain ⟨α, e, av, -⟩ := id h'
  refine (CentralCharacterReciprocity.of_ae K (tw.frob.and (Z.PartialLFunctionIdentity.ae_unr av))).mono fun w ⟨v, u, a, b⟩ ϖ hϖ => ?_
  obtain ⟨φ, fr⟩ := Z.PartialLFunctionIdentity.exists_frob f v
  rw [eulerAt_eq hG u, eulerAt_eq (tw.field.trans hG) u, 𝔰.ι_eq, (idelic_spec h'.isChar).1.frob v w u (e ▸ b) φ ϖ (hG ▸ fr) hϖ]
  exact a φ fr

end ArtinSoluble.L.Op
