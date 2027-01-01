import Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.CharactersSeparatePoints
import Functoriality.SmallRank.GaloisRepresentations.TaylorWilesSystems.CongruenceGradedPieces
import Functoriality.SmallRank.GaloisRepresentations.TaylorWilesSystems.IwahoriLevelTypes
import Functoriality.SmallRank.GaloisRepresentations.TaylorWilesSystems.Uniformisers
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.HeckeModuleSystems
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (Small)
noncomputable section
namespace AutomorphicTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : AutomorphicTaylorWilesLevelData c)
lemma mem_taylorWilesPlaceFinset {v : Pl c.L} : v ∈ d.TaylorWilesPlaceFinset ↔ ∃ i, d.w i = v := by simp [TaylorWilesPlaceFinset]
lemma good_of_mem_taylorWilesPlaceFinset {v : Pl c.L} (h : v ∈ d.TaylorWilesPlaceFinset) : Gd c.F c.T v := by
  obtain ⟨i, rfl⟩ := d.mem_taylorWilesPlaceFinset.1 h; exact d.taylorWiles_place_good i
lemma apart_of_mem_taylorWilesPlaceFinset {v v' : Pl c.L} (h : v ∈ d.TaylorWilesPlaceFinset) (h' : v' ∈ d.TaylorWilesPlaceFinset) (hne : v ≠ v') : Apart c.F v v' := by
  obtain ⟨i, rfl⟩ := d.mem_taylorWilesPlaceFinset.1 h
  obtain ⟨j, rfl⟩ := d.mem_taylorWilesPlaceFinset.1 h'
  exact d.w_apart i j fun e => hne (e ▸ rfl)
lemma q2_n_le (i : Fin d.q) : d.n i ≤ c.a := by
  refine (Multiset.count_le_card _ _).trans ?_
  refine (Polynomial.card_roots' _).trans ?_
  rw [Matrix.charpoly_natDegree_eq_dim]; simp
lemma monotone_bQ_and_lt_rank (v : Pl c.L) (h : ∃ i, d.w i = v) : Monotone (d.bQ v) ∧ ∀ i, d.bQ v i < c.a := by
  have hn := d.q2_n_le (d.idx v h)
  simp only [bQ, dif_pos h]
  split_ifs with e
  · exact ⟨fun _ _ _ => le_rfl, fun i => by have := i.2; simp; omega⟩
  · refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have := Fin.le_def.1 hij
      simp only [b2]; split_ifs <;> omega
    · have := i.2
      simp only [b2]; split_ifs <;> omega
lemma ℓ_spec (v : Pl c.L) (h : ∃ i, d.w i = v) :
    (∀ x y, Valued.v x = 1 → Valued.v y = 1 → d.ℓ v (x * y) = d.ℓ v x + d.ℓ v y) ∧
    ∀ x, Valued.v (x - 1) < 1 → d.ℓ v x = 0 := by
  obtain ⟨i, rfl⟩ := id h
  have hd : c.l ^ d.N ∣ Ideal.absNorm (d.w i).asIdeal - 1 :=
    (pow_dvd_pow _ (by omega)).trans (d.w_norm i)
  have e : d.ℓ (d.w i) = Classical.choose (c.tameLog c.L (d.w i) (c.l ^ d.N)
      (pow_pos (Fact.out : c.l.Prime).pos _) hd) := by
    simp only [ℓ, dif_pos hd]
  have := Classical.choose_spec (c.tameLog c.L (d.w i) (c.l ^ d.N) (pow_pos (Fact.out : c.l.Prime).pos _) hd)
  rw [e]
  exact ⟨this.1, this.2.1⟩
lemma χA_tame (v : Pl c.L) (h : ∃ i, d.w i = v) (j : Fin c.a) : IsTameChar v (d.χA v j) := by
  obtain ⟨h1, h2⟩ := d.ℓ_spec v h
  by_cases e : j.val = blk c.a (d.n (d.idx v h))
  · have hχ : ∀ y, d.χA v j y = AddMonoidAlgebra.single (Pi.single (d.idx v h) (d.ℓ v y)) 1 := fun y => by
      simp only [χA, dif_pos h, if_pos e]
    refine ⟨?_, fun x y hx hy => ?_, fun x hx => ?_⟩
    · rw [hχ, h2 1 (by simp)]; simp [AddMonoidAlgebra.one_def]
    · rw [hχ, hχ, hχ, h1 x y hx hy, AddMonoidAlgebra.single_mul_single, Pi.single_add, mul_one]
    · rw [hχ, h2 x hx]; simp [AddMonoidAlgebra.one_def]
  · have hχ : ∀ y, d.χA v j y = 1 := fun y => by simp only [χA, dif_pos h, if_neg e]
    exact ⟨hχ 1, fun x y _ _ => by simp [hχ], fun x _ => hχ x⟩
lemma q2_adm {A' : Type} [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') :
    Adm c.F c.T d.TaylorWilesPlaceFinset d.bQ (fun v j y => φ (d.χA v j y)) :=
  ⟨fun v hv => ⟨d.good_of_mem_taylorWilesPlaceFinset hv, (d.monotone_bQ_and_lt_rank v (d.mem_taylorWilesPlaceFinset.1 hv)).1, (d.monotone_bQ_and_lt_rank v (d.mem_taylorWilesPlaceFinset.1 hv)).2,
    fun j => GroupRingTwist.tame_map φ (d.χA_tame v (d.mem_taylorWilesPlaceFinset.1 hv) j)⟩, fun _ h _ h' e => d.apart_of_mem_taylorWilesPlaceFinset h h' e⟩
instance grLocal : IsLocalRing (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := (c.gRloc c.l c.E d.q d.N c.res.fd).1
lemma gr_max (x : PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :
    x ∈ maximalIdeal (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) ↔ ‖(PolarisedDeformation.aug c.E d.q d.N x : Ql c.l)‖ < 1 := by
  obtain ⟨i, -, h⟩ := c.gRloc c.l c.E d.q d.N c.res.fd
  exact h x
def τA (k : c.κ) (g : c.Γ) : Matrix c.ι c.ι (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := (c.τ k g).map d.alg
end AutomorphicTaylorWilesLevelData
end
end LR.HeckeModuleSystems
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.HeckeModuleSystems
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (Vop)
noncomputable section
namespace AutomorphicTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : AutomorphicTaylorWilesLevelData c)
lemma notMem_taylorWilesPlaceFinset_of_JT (j : d.JT) : j.1.1.1 ∉ d.TaylorWilesPlaceFinset := fun h => UnitaryFormTowers.not_apart_self _ (j.2 _ h)
lemma OpQ_mem_SQ (k : c.κ) (A' : Type) [CommRing A'] (ψ' : OE c.E →+* A') (χ' : ∀ v : Pl c.L, Fin c.a → Fv v → A')
    (hχ : Adm c.F c.T d.TaylorWilesPlaceFinset d.bQ χ') (j : d.JT ⊕ Fin d.q) :
    ∀ f ∈ d.AutomorphicTaylorWilesLevelForms k A' ψ' χ', d.OpQ A' ψ' χ' j f ∈ d.AutomorphicTaylorWilesLevelForms k A' ψ' χ' := by
  have hinv : ∀ w, Gd c.F c.T w → ∀ g h, (fun g => (c.τ k g).map ψ') (g * c.D.i w h) =
      (fun g => (c.τ k g).map ψ') g := fun w hw g h => by simp only [(c.𝒜 k).inv w hw g h]
  have hrep : RepOn c.U fun g => (c.τ k g).map ψ' := repOn_map (c.𝒜 k).rep ψ'
  intro f hf
  rcases j with j | i
  · exact c.hkS c.a c.F c.L c.T c.Γ c.U c.Δ c.D c.ι A' _ d.TaylorWilesPlaceFinset d.bQ χ' j.1.1.1 (Kx _ c.a) 1 _ c.finIdx hrep hinv
      hχ j.1.2.1 (fun w' h _ => j.2 w' h) (fun h => absurd h (d.notMem_taylorWilesPlaceFinset_of_JT j)) (fun _ => ⟨rfl, rfl⟩)
      (fun _ _ _ => rfl) f hf
  · show d.Vop A' ψ' χ' i f ∈ _
    rw [Vop, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun m _ => ?_
    rw [LinearMap.smul_apply]
    refine Submodule.smul_mem _ _ ?_
    have hw : d.w i ∈ d.TaylorWilesPlaceFinset := d.mem_taylorWilesPlaceFinset.2 ⟨i, rfl⟩
    refine c.hkS c.a c.F c.L c.T c.Γ c.U c.Δ c.D c.ι A' _ d.TaylorWilesPlaceFinset d.bQ χ' (d.w i) (Par _ (d.bQ (d.w i)))
      (chB _ _ (χ' (d.w i))) _ c.finIdx hrep hinv hχ (d.taylorWiles_place_good i) (fun w' h e => d.apart_of_mem_taylorWilesPlaceFinset hw h (Ne.symm e))
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd hw h) ?_ f hf
    exact ((c.finIdx c.L (d.w i) c.a (d.bQ (d.w i)) (d.bQ (d.w i)) 1).2.2 A' c.a (χ' (d.w i)) (hχ.1 _ hw).2.2.2).2.2 _ _
lemma map_sphericalHeckeOperator_apply {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (w : Pl c.L) (f : c.Γ → c.ι → A) :
    pf φ (c.SphericalHeckeOperator A w f) = c.SphericalHeckeOperator A' w (pf φ f) := by
  have := changeCoeff_doubleCoset_hecke c.D c.ι A A' w _ 1 (diagonalPowerOnSet (c.unif w) (firstS c.a 1)) φ c.finIdx (.inl rfl) f
  simp only [Pi.one_apply, map_one] at this
  exact this
lemma OpQ_inl {A : Type} [CommRing A] (ψ : OE c.E →+* A) (χ : ∀ v : Pl c.L, Fin c.a → Fv v → A) (j : d.JT) :
    d.OpQ A ψ χ (.inl j) = c.SphericalHeckeOperator A j.1.1.1 := rfl
lemma OpQ_inr {A : Type} [CommRing A] (ψ : OE c.E →+* A) (χ : ∀ v : Pl c.L, Fin c.a → Fv v → A) (i : Fin d.q) :
    d.OpQ A ψ χ (.inr i) = d.Vop A ψ χ i := rfl
lemma map_OpQ_apply {A A' : Type} [CommRing A] [CommRing A'] (ψ : OE c.E →+* A) (χ : ∀ v : Pl c.L, Fin c.a → Fv v → A)
    (φ : A →+* A') (j : d.JT ⊕ Fin d.q) (f : c.Γ → c.ι → A) :
    pf φ (d.OpQ A ψ χ j f) = d.OpQ A' (φ.comp ψ) (fun v j y => φ (χ v j y)) j (pf φ f) := by
  rcases j with j | i
  · rw [OpQ_inl, OpQ_inl]
    exact map_sphericalHeckeOperator_apply φ _ f
  · rw [OpQ_inr, OpQ_inr]
    simp only [Vop, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [IntegralEigenvalues₂.mapCoeff_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [IntegralEigenvalues₂.pf_smul, changeCoeff_doubleCoset_hecke c.D c.ι A A' _ _ _ _ φ c.finIdx (.inr ⟨_, rfl⟩) f]
    have : (fun h => φ (chB (d.w i) (d.bQ (d.w i)) (χ (d.w i)) h)) =
        chB (d.w i) (d.bQ (d.w i)) (fun j y => φ (χ (d.w i) j y)) := by
      funext h; simp [chB, map_prod]
    rw [this]
    rfl
def TaylorWilesOperatorsBaseChange (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') : d.JT ⊕ Fin d.q → Module.End A' (c.Γ → c.ι → A') :=
  d.OpQ A' (φ.comp d.alg) (fun v j y => φ (d.χA v j y))
def AutomorphicBaseChangedLevelForms (k : c.κ) (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') : Submodule A' (c.Γ → c.ι → A') :=
  d.AutomorphicTaylorWilesLevelForms k A' (φ.comp d.alg) (fun v j y => φ (d.χA v j y))
end AutomorphicTaylorWilesLevelData
end
end LR.HeckeModuleSystems
end
end AutomorphyLifting
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.HeckeModuleSystems
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (cap)
end LR.HeckeModuleSystems
end
end AutomorphyLifting
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.HeckeModuleSystems
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (residueMap_eq_zero_iff₅)
end LR.HeckeModuleSystems
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.HeckeModuleSystems
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (mem_lev)
noncomputable section
namespace AutomorphicTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : AutomorphicTaylorWilesLevelData c)
abbrev lam : Ideal (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := PolarisedDeformation.maximalIdealExtension c.E (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
abbrev BB : Type := PolarisedDeformation.DiamondGroupRing c.E d.q d.N ⧸ d.lam
abbrev pB : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* d.BB := Ideal.Quotient.mk d.lam
lemma lam_le : d.lam ≤ maximalIdeal (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := Ideal.span_le.2 (by
  rintro _ ⟨o, ho, rfl⟩
  rw [SetLike.mem_coe, gr_max, aug_alg]
  exact ho)
instance heckeAlgebra_nontrivial : Nontrivial d.BB :=
  Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top d.lam_le)
instance pbLocal : IsLocalHom d.pB := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
instance bbLocal : IsLocalRing d.BB := IsLocalRing.of_surjective d.pB Ideal.Quotient.mk_surjective
end AutomorphicTaylorWilesLevelData
end
end LR.HeckeModuleSystems
end
end AutomorphyLifting
