import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Tower

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X.toBase}

theorem tw_a_mem {T : Pre0 A} {d : X.F} (hd : d ∈ T.D) (u : T.KK) :
    T.a d u = T.act ⟨_, (hd : SemidirectProduct.inl d ∈ T.E)⟩ u := by
  simp only [Pre0.a, dif_pos (show SemidirectProduct.inl d ∈ T.E from hd)]

theorem tw_a_mul {T : Pre0 A} {d d' : X.F} (hd : d ∈ T.D) (hd' : d' ∈ T.D) (u : T.KK) :
    T.a (d * d') u = T.a d (T.a d' u) := by
  rw [tw_a_mem (T.D.mul_mem hd hd'), tw_a_mem hd, tw_a_mem hd']
  have : (⟨SemidirectProduct.inl (d * d'), (T.D.mul_mem hd hd' : SemidirectProduct.inl (d * d') ∈ T.E)⟩ : T.E) =
      ⟨_, (hd : SemidirectProduct.inl d ∈ T.E)⟩ * ⟨_, (hd' : SemidirectProduct.inl d' ∈ T.E)⟩ :=
    Subtype.ext (map_mul SemidirectProduct.inl d d')
  rw [this, map_mul]; rfl

theorem tw_a_eq {T : Pre0 A} {d d' : X.F} (hd : d ∈ T.D) (hd' : d' ∈ T.D) (h : ∀ u, T.a d u = T.a d' u) :
    d = d' := by
  have h1 : T.act ⟨_, (hd : SemidirectProduct.inl d ∈ T.E)⟩ = T.act ⟨_, (hd' : SemidirectProduct.inl d' ∈ T.E)⟩ := by
    ext u; rw [← tw_a_mem hd, ← tw_a_mem hd', h u]
  have h2 := congrArg Subtype.val (T.faith h1)
  exact SemidirectProduct.inl_injective h2

variable (Φ : Fam A) (T : Pre0 A) (τ : T.KK →+* Φ.C 0)

theorem tw_cov_uniq {σ : (Φ.z 0).G.De} {d d' : X.F} (h : Φ.Cov T τ σ d) (h' : Φ.Cov T τ σ d') : d = d' :=
  tw_a_eq h.1 h'.1 fun u => τ.injective (by rw [← h.2, ← h'.2])

theorem tw_cov_mul {σ σ' : (Φ.z 0).G.De} {d d' : X.F} (h : Φ.Cov T τ σ d) (h' : Φ.Cov T τ σ' d') :
    Φ.Cov T τ (σ * σ') (d * d') := by
  refine ⟨T.D.mul_mem h.1 h'.1, fun u => ?_⟩
  rw [tw_a_mul h.1 h'.1, ← h.2, ← h'.2]; rfl

theorem tw_cov_one : Φ.Cov T τ 1 1 := by
  refine ⟨T.D.one_mem, fun u => ?_⟩
  rw [tw_a_mem T.D.one_mem]
  have : (⟨SemidirectProduct.inl 1, (T.D.one_mem : SemidirectProduct.inl (1 : X.F) ∈ T.E)⟩ : T.E) = 1 :=
    Subtype.ext (map_one _)
  rw [this, map_one]; rfl

theorem tw_cov_inv {σ : (Φ.z 0).G.De} {d : X.F} (h : Φ.Cov T τ σ d) : Φ.Cov T τ σ⁻¹ d⁻¹ := by
  refine ⟨T.D.inv_mem h.1, fun u => ?_⟩
  have h1 : σ.1 (τ (T.a d⁻¹ u)) = τ u := by
    rw [h.2, ← tw_a_mul h.1 (T.D.inv_mem h.1), mul_inv_cancel, tw_a_mem T.D.one_mem]
    have : (⟨SemidirectProduct.inl 1, (T.D.one_mem : SemidirectProduct.inl (1 : X.F) ∈ T.E)⟩ : T.E) = 1 :=
      Subtype.ext (map_one _)
    rw [this, map_one]; rfl
  rw [← h1]
  change (σ.1⁻¹) (σ.1 _) = _
  simp

theorem tw_q_mul {q : (Φ.z 0).G.De → X.F} (hq : Φ.IsDecompositionLift₂ T τ q) {σ σ' : (Φ.z 0).G.De}
    (h : Φ.Cov T τ σ (q σ)) (h' : Φ.Cov T τ σ' (q σ')) :
    Φ.Cov T τ (σ * σ') (q (σ * σ')) ∧ q (σ * σ') = q σ * q σ' := by
  have hm := tw_cov_mul Φ T τ h h'
  have hq' := hq _ ⟨_, hm⟩
  exact ⟨hq', tw_cov_uniq Φ T τ hq' hm⟩

def twW {q : (Φ.z 0).G.De → X.F} (hq : Φ.IsDecompositionLift₂ T τ q) (V : Subgroup X.F) : Subgroup (Φ.z 0).G.De where
  carrier := {σ | Φ.Cov T τ σ (q σ) ∧ q σ ∈ V}
  mul_mem' := fun {σ σ'} h h' => by
    obtain ⟨h1, h2⟩ := tw_q_mul Φ T τ hq h.1 h'.1
    exact ⟨h1, h2 ▸ V.mul_mem h.2 h'.2⟩
  one_mem' := by
    have h1 := hq 1 ⟨_, tw_cov_one Φ T τ⟩
    have h2 := tw_cov_uniq Φ T τ h1 (tw_cov_one Φ T τ)
    exact ⟨h1, h2 ▸ V.one_mem⟩
  inv_mem' := fun {σ} h => by
    have hi := tw_cov_inv Φ T τ h.1
    have h1 := hq _ ⟨_, hi⟩
    have h2 := tw_cov_uniq Φ T τ h1 hi
    exact ⟨h1, h2 ▸ V.inv_mem h.2⟩

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Tw
end

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X.toBase}

def congruenceKernelSubgroup (V : Subgroup X.F) {h : ℕ} (P : X.F → Fin h → ℤ_[p]) (hP : ∀ i, IsHom p V fun v => P v i) (k : ℕ) :
    Subgroup X.F where
  carrier := {v | v ∈ V ∧ ∀ i, (p : ℤ_[p]) ^ k ∣ P v i}
  mul_mem' := fun {v w} hv hw => ⟨V.mul_mem hv.1 hw.1, fun i => by
    have h1 : P (v * w) i = P v i + P w i := (hP i).2 v hv.1 w hw.1
    rw [h1]; exact dvd_add (hv.2 i) (hw.2 i)⟩
  one_mem' := ⟨V.one_mem, fun i => by
    have h1 := (hP i).2 1 V.one_mem 1 V.one_mem
    rw [mul_one] at h1
    have h0 : P 1 i = 0 := by linear_combination -h1
    rw [h0]; exact dvd_zero _⟩
  inv_mem' := fun {v} hv => ⟨V.inv_mem hv.1, fun i => by
    have h1 := (hP i).2 v⁻¹ (V.inv_mem hv.1) v hv.1
    have h2 := (hP i).2 1 V.one_mem 1 V.one_mem
    rw [inv_mul_cancel] at h1
    rw [mul_one] at h2
    have h0 : P v⁻¹ i = - P v i := by linear_combination -h1 - h2
    rw [h0]; exact (dvd_neg).2 (hv.2 i)⟩

theorem tw_congruenceKernelSubgroup_open (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) {h : ℕ} (P : X.F → Fin h → ℤ_[p])
    (hP : ∀ i, IsHom p V fun v => P v i) (k : ℕ) : IsOpen (congruenceKernelSubgroup V P hP k : Set X.F) := by
  have he : (congruenceKernelSubgroup V P hP k : Set X.F) =
      (V : Set X.F) ∩ ⋂ i, ((V : Set X.F) ∩ (fun v => P v i) ⁻¹' {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x}) := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, SetLike.mem_coe]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun i => ⟨h1, h2 i⟩⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun i => (h2 i).2⟩
  rw [he]
  exact hV.inter (isOpen_iInter_of_finite fun i => (hP i).1.isOpen_inter_preimage hV (tw_open_dvd k))

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Tw
end

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X.toBase}

def semidirectConjHom (e : ArithSemidirectProduct A) : X.F →* X.F := (MulAut.conj e.left).toMonoidHom.comp (A.ρ1 e.right).toMonoidHom

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Tw
end

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X.toBase}

theorem levelMatrixAction_one (hNL : LevelMatricesCocycle p) (Φ : Fam A) (l : ℕ) (y : Φ.J l → Φ.C 0) : Φ.nv l 1 y = y := by
  have h1 : Φ.N l (SemidirectProduct.inl 1) = 1 := (hNL X A Φ.toSc l).2.1 1 (Φ.V l).one_mem
  rw [map_one] at h1
  simp only [Sc.nv, h1]
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

theorem overQ_deck_comp {Φ : Fam A} {T : Pre0 A} {τ : T.KK →+* Φ.C 0} (hτ : Φ.IsEmbeddingOverPadicAlgClosure₂ τ) (σ : (Φ.z 0).G.De) :
    Φ.IsEmbeddingOverPadicAlgClosure₂ (σ.1.toRingHom.comp τ) := fun s => by
  change σ.1 (τ _) = _
  rw [hτ s]; exact gaussGalois_apply_io _ σ _

theorem tw_chain_sig (hYY : LimitPointProperties p) (hNL : LevelMatricesCocycle p) (hG : G0 X) {Φ : Fam A} {a : Φ.J 0} {T : Pre0 A}
    {f : ∀ l, Φ.J l → T.KK} {τ : T.KK →+* Φ.C 0} (hT : Φ.IsClosedTowerGeneratedByMatrixFamily T f) (hP : Φ.MapsGeneratorsToChain₃ a T f τ) (σ : (Φ.z 0).G.De) :
    Φ.Chain a fun m j => σ.1 (τ (f m j)) := by
  intro m
  refine ⟨?_, fun j => by simp only [hT.2.2.1 m j]⟩
  have hc := (hYY X A hG Φ a m).2 _ (hP.2.2 m).1
  have hS : ∀ s : Qb p, (σ.1.toRingHom.comp τ) (algebraMap (Qb p) T.KK s) =
      (Φ.z 0).G.io (algebraMap (Qb p) ℂ_[p] (gl (1 : ArithSemidirectProduct A) s)) := fun s => by
    rw [overQ_deck_comp hP.1 σ s]
    simp [gl]
  have hsum : ∑ j, (Φ.z 0).G.θ j * (σ.1.toRingHom.comp τ) (f m (Φ.ι0 m j)) = 0 := by
    have h0 := hc.2.2.2.2.1
    have h1 := congrArg σ.1 h0
    rw [map_sum, map_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, tw_fix_θ]; rfl
  have h := hc.1 1 Φ.E0.one_mem T.KK (f m) τ (σ.1.toRingHom.comp τ) hP.1 (fun j => rfl) hS hsum
  rw [levelMatrixAction_one hNL] at h
  exact h

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Tw
end

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X.toBase}

theorem tw_index (hYY : LimitPointProperties p) (hNL : LevelMatricesCocycle p) (hCnt : OrbitCountBound p) (hG : G0 X) {Φ : Fam A}
    {a : Φ.J 0} {T : Pre0 A} {f : ∀ l, Φ.J l → T.KK} {τ : T.KK →+* Φ.C 0} (hT : Φ.IsClosedTowerGeneratedByMatrixFamily T f)
    (hP : Φ.MapsGeneratorsToChain₃ a T f τ) {q : (Φ.z 0).G.De → X.F} (hq : Φ.IsDecompositionLift₂ T τ q) (l : ℕ) :
    (twW Φ T τ hq (Φ.V l)).index < (Φ.M l).R := by
  set W := twW Φ T τ hq (Φ.V l)
  have key : ∀ (n : ℕ) (r : Fin n → (Φ.z 0).G.De),
      (∀ i j, (QuotientGroup.mk (r i) : (Φ.z 0).G.De ⧸ W) = QuotientGroup.mk (r j) → i = j) →
      n < (Φ.M l).R := by
    intro n r hr
    refine (hCnt X A hG Φ a).2.1 l n (fun i m j => (r i).1 (τ (f m j)))
      (fun i => tw_chain_sig hYY hNL hG hT hP (r i)) fun i j v hv hvv => ?_
    have hV0 : v ∈ Φ.V 0 := (hNL X A Φ.toSc l).2.2.2.2.2.2.1 hv
    obtain ⟨hD, hu⟩ := hT.2.2.2.2.2 v hV0 ((r j).1.toRingHom.comp τ) ((r i).1.toRingHom.comp τ)
      (overQ_deck_comp hP.1 _) (overQ_deck_comp hP.1 _) fun m => (hvv m).symm
    have hc : Φ.Cov T τ ((r j)⁻¹ * r i) v := by
      refine ⟨hD, fun u => ?_⟩
      have h1 : (r i).1 (τ u) = (r j).1 (τ (T.a v u)) := hu u
      change ((r j).1⁻¹) ((r i).1 (τ u)) = _
      rw [h1]; simp
    have hc' := hq _ ⟨_, hc⟩
    have hW : (r j)⁻¹ * r i ∈ W := ⟨hc', (tw_cov_uniq Φ T τ hc' hc) ▸ hv⟩
    exact (hr j i (QuotientGroup.eq.2 hW)).symm
  have h1 : 1 < (Φ.M l).R := key 1 (fun _ => 1) fun i j _ => Subsingleton.elim i j
  by_cases hfin : Finite ((Φ.z 0).G.De ⧸ W)
  · let e := Finite.equivFin ((Φ.z 0).G.De ⧸ W)
    have := key _ (fun i => (e.symm i).out) fun i j hij => by
      rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at hij
      exact e.symm.injective hij
    exact this
  · have : Infinite ((Φ.z 0).G.De ⧸ W) := not_finite_iff_infinite.1 hfin
    rw [Subgroup.index, Nat.card_eq_zero_of_infinite]
    omega

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Tw
end
