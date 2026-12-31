import Functoriality.SmallRank.RealGroups.Capelli.Eigenfunctional
import Functoriality.Statements.Statements.AutomorphicRepresentations.Defs
import Functoriality.Statements.AutomorphicForms.IsobaricSums.CapelliOperator
import Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.IteratedInduction
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
import Functoriality.Statements.AutomorphicForms.IsobaricSums.ArchimedeanDerivatives
import Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Functoriality.Statements.AutomorphicForms.IsobaricSums.Admissibility
import Functoriality.Statements.AutomorphicForms.FiniteVectors.EquivariantMaps
import Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.IsobaricSums
import Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Functoriality.SmallRank.Assembly.MainTheorems.ConditionalDeclarations
section
open Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IsobaricSumTheory.CapelliDeterminantNilradical
open RamanujanSelberg RamanujanSelberg.CapelliConjugation
variable {r : ℕ} {m : Fin r → ℕ}
abbrev BlockSigmaIndex (m : Fin r → ℕ) := Σ i, Fin (m i)
abbrev blockOfIndex₂ (m : Fin r → ℕ) (c : Fin (∑ i, m i)) : Fin r := (finSigmaFinEquiv.symm c).1
abbrev blockSigmaEquiv (m : Fin r → ℕ) : BlockSigmaIndex m ≃ Fin (∑ i, m i) := finSigmaFinEquiv
theorem sig_val (x : BlockSigmaIndex m) : (blockSigmaEquiv m x : ℕ) = ∑ j with j < x.1, m j + x.2 := by
  rw [finSigmaFinEquiv_apply]
  congr 1
  refine Finset.sum_bij (fun l _ => Fin.castLE x.1.2.le l) (fun l _ => ?_) (fun a _ b _ h => ?_) (fun l hl => ?_)
    fun _ _ => rfl
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, l.2⟩
  · exact Fin.castLE_injective _ h
  · exact ⟨⟨l, (Finset.mem_filter.1 hl).2⟩, Finset.mem_univ _, rfl⟩
theorem sig_lt {x x' : BlockSigmaIndex m} (h : x.1 < x'.1) : blockSigmaEquiv m x < blockSigmaEquiv m x' := by
  rw [Fin.lt_def, sig_val, sig_val]
  have h1 : ∑ j ∈ insert x.1 (Finset.univ.filter (· < x.1)), m j ≤ ∑ j with j < x'.1, m j := by
    refine Finset.sum_le_sum_of_subset fun j hj => ?_
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hj with rfl | hj
    · exact h
    · exact hj.trans h
  rw [Finset.sum_insert (by simp)] at h1
  have h3 := x.2.2
  omega
theorem blk_lt {c d : Fin (∑ i, m i)} (h : blockOfIndex₂ m c < blockOfIndex₂ m d) : c < d := by
  simpa using sig_lt h
theorem tot_eq (i : Fin r) : ∑ j, m j = ∑ j with j < i, m j + m i + ∑ j with i < j, m j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i), add_assoc]
  congr 1
  have : Finset.univ.filter (fun j => ¬ j < i) = insert i (Finset.univ.filter (i < ·)) := by
    ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [this, Finset.sum_insert (by simp)]
def bPerm (τ : ∀ i, Equiv.Perm (Fin (m i))) : Equiv.Perm (Fin (∑ i, m i)) :=
  (blockSigmaEquiv m).permCongr (Equiv.Perm.sigmaCongrRight τ)
theorem bPerm_ap (τ : ∀ i, Equiv.Perm (Fin (m i))) (x : BlockSigmaIndex m) : bPerm τ (blockSigmaEquiv m x) = blockSigmaEquiv m ⟨x.1, τ x.1 x.2⟩ := by
  simp [bPerm]
theorem bPerm_inj : Function.Injective (bPerm (m := m)) := fun τ τ' h => by
  funext i
  refine Equiv.ext fun a => ?_
  have := congrArg (fun σ : Equiv.Perm _ => σ (blockSigmaEquiv m ⟨i, a⟩)) h
  simpa [bPerm_ap] using this
theorem bPerm_range (σ : Equiv.Perm (Fin (∑ i, m i))) (h : ∀ c, blockOfIndex₂ m (σ c) = blockOfIndex₂ m c) : σ ∈ Set.range (bPerm (m := m)) := by
  have k : ∀ i (a : Fin (m i)), ∃ b : Fin (m i), σ (blockSigmaEquiv m ⟨i, a⟩) = blockSigmaEquiv m ⟨i, b⟩ := by
    intro i a
    have := h (blockSigmaEquiv m ⟨i, a⟩)
    obtain ⟨⟨j, b⟩, e⟩ := (blockSigmaEquiv m).surjective (σ (blockSigmaEquiv m ⟨i, a⟩))
    rw [← e] at this ⊢
    simp only [blockOfIndex₂, Equiv.symm_apply_apply] at this
    subst this
    exact ⟨b, rfl⟩
  choose f hf using k
  have inj : ∀ i, Function.Injective (f i) := fun i a b e => by
    have : σ (blockSigmaEquiv m ⟨i, a⟩) = σ (blockSigmaEquiv m ⟨i, b⟩) := by rw [hf, hf, e]
    simpa using this
  refine ⟨fun i => Equiv.ofBijective (f i) (Finite.injective_iff_bijective.1 (inj i)), Equiv.ext fun c => ?_⟩
  obtain ⟨⟨i, a⟩, rfl⟩ := (blockSigmaEquiv m).surjective c
  rw [bPerm_ap, hf]; rfl
theorem bPerm_sign (τ : ∀ i, Equiv.Perm (Fin (m i))) : (bPerm τ).sign = ∏ i, (τ i).sign := by
  rw [bPerm, Equiv.Perm.sign_permCongr]
  let F : (∀ i, Equiv.Perm (Fin (m i))) →* ℤˣ := Equiv.Perm.sign.comp (Equiv.Perm.sigmaCongrRightHom fun i => Fin (m i))
  let F' : (∀ i, Equiv.Perm (Fin (m i))) →* ℤˣ := ∏ i, Equiv.Perm.sign.comp (Pi.evalMonoidHom (fun i => Equiv.Perm (Fin (m i))) i)
  have : F = F' := by
    refine MonoidHom.pi_ext fun i x => ?_
    have e : ∀ x, F' (Pi.mulSingle i x) = x.sign := fun x => by
      simp only [F', MonoidHom.finsetProd_apply, MonoidHom.comp_apply, Pi.evalMonoidHom_apply]
      rw [Finset.prod_eq_single i (fun j _ h => by rw [Pi.mulSingle_eq_of_ne h, map_one]) (by simp), Pi.mulSingle_eq_same]
    rw [e]
    induction x using Equiv.Perm.swap_induction_on with
    | one => simp
    | swap_mul f a b h ih =>
      rw [Pi.mulSingle_mul, map_mul, map_mul, ih]
      congr 1
      have : Equiv.Perm.sigmaCongrRightHom (fun i => Fin (m i)) (Pi.mulSingle i (Equiv.swap a b)) =
          Equiv.swap (⟨i, a⟩ : BlockSigmaIndex m) ⟨i, b⟩ := by
        refine Equiv.ext fun ⟨j, c⟩ => ?_
        by_cases q : j = i
        · subst q
          simp only [Equiv.Perm.sigmaCongrRightHom_apply, Equiv.Perm.sigmaCongrRight, Equiv.sigmaCongrRight_apply,
            Pi.mulSingle_eq_same]
          exact (Function.Injective.swap_apply (sigma_mk_injective (β := fun i => Fin (m i)) (i := j)) a b c).symm
        · rw [Equiv.swap_apply_of_ne_of_ne (by simp [q]) (by simp [q])]
          simp [Equiv.Perm.sigmaCongrRight, Pi.mulSingle_eq_of_ne q]
      simp only [F, MonoidHom.comp_apply, this]
      rw [Equiv.Perm.sign_swap h, Equiv.Perm.sign_swap (by simpa using h)]
  have := DFunLike.congr_fun this τ
  simpa [F, F'] using this
def cols (m : Fin r → ℕ) : List (BlockSigmaIndex m) := ((List.finRange (∑ i, m i)).map Fin.rev).map (blockSigmaEquiv m).symm
theorem pairwise_gt_map_rev_finRange (n : ℕ) : ((List.finRange n).map Fin.rev).Pairwise (· > ·) := by
  rw [List.pairwise_map]
  exact (List.pairwise_lt_finRange n).imp fun {a b} h => Fin.rev_lt_rev.2 h
theorem rev_mem {n : ℕ} (d : Fin n) : d ∈ (List.finRange n).map Fin.rev :=
  List.mem_map.2 ⟨d.rev, List.mem_finRange _, Fin.rev_rev d⟩
theorem cols_filter (i : Fin r) : (cols m).filter (fun x => x.1 = i) =
    ((List.finRange (m i)).map Fin.rev).map (Sigma.mk i) := by
  have p1 : (cols m).Pairwise fun x y => blockSigmaEquiv m x > blockSigmaEquiv m y := by
    rw [cols, List.pairwise_map]
    simpa using pairwise_gt_map_rev_finRange _
  have p2 : (((List.finRange (m i)).map Fin.rev).map (Sigma.mk (β := fun i => Fin (m i)) i)).Pairwise
      fun x y => blockSigmaEquiv m x > blockSigmaEquiv m y := by
    rw [List.pairwise_map]
    refine (pairwise_gt_map_rev_finRange _).imp fun {a b} h => ?_
    have h' : b.val < a.val := h
    show blockSigmaEquiv m _ < blockSigmaEquiv m _
    rw [Fin.lt_def, sig_val, sig_val]
    simpa using h'
  have nd : ∀ L : List (BlockSigmaIndex m), (L.Pairwise fun x y => blockSigmaEquiv m x > blockSigmaEquiv m y) → L.Nodup := fun L h =>
    h.imp fun {a b} q e => by rw [e] at q; exact lt_irrefl _ q
  refine List.Perm.eq_of_pairwise (fun a b _ _ h h' => absurd h (not_lt.2 h'.le)) (p1.filter _) p2 ?_
  refine (List.perm_ext_iff_of_nodup (nd _ (p1.filter _)) (nd _ p2)).2 fun ⟨j, a⟩ => ?_
  have : (⟨j, a⟩ : BlockSigmaIndex m) ∈ cols m := List.mem_map.2 ⟨blockSigmaEquiv m ⟨j, a⟩, rev_mem _, by simp⟩
  constructor
  · intro h
    have : j = i := by simpa using (List.mem_filter.1 h).2
    subst this
    exact List.mem_map.2 ⟨a, rev_mem _, rfl⟩
  · intro h
    obtain ⟨b, -, e⟩ := List.mem_map.1 h
    exact List.mem_filter.2 ⟨this, by simpa using (congrArg Sigma.fst e).symm⟩
theorem prod_single {A : Fin r → Type} [∀ i, Monoid (A i)] (t : ∀ i, Fin (m i) → A i) (L : List (BlockSigmaIndex m)) (i : Fin r) :
    (L.map fun x => (Pi.mulSingle x.1 (t x.1 x.2) : ∀ i, A i)).prod i =
      ((L.filter fun x => x.1 = i).map fun x => (Pi.mulSingle x.1 (t x.1 x.2) : ∀ i, A i) i).prod := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.map_cons, List.prod_cons, Pi.mul_apply, ih]
    by_cases q : x.1 = i
    · rw [List.filter_cons_of_pos (by simpa using q), List.map_cons, List.prod_cons]
    · rw [List.filter_cons_of_neg (by simpa using q), Pi.mulSingle_eq_of_ne (Ne.symm q), one_mul]
theorem prod_cols {A : Fin r → Type} [∀ i, Monoid (A i)] (t : ∀ i, Fin (m i) → A i) :
    ((cols m).map fun x => (Pi.mulSingle x.1 (t x.1 x.2) : ∀ i, A i)).prod =
      fun i => (((List.finRange (m i)).map Fin.rev).map (t i)).prod := by
  funext i
  rw [prod_single, cols_filter, List.map_map]
  congr 1
  exact List.map_congr_left fun a _ => by simp
section ev
variable {W V U : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  (res : W →ₗ[ℂ] V) (S : Submodule ℂ W) (E : Fin (∑ i, m i) → Fin (∑ i, m i) → Module.End ℂ W)
theorem res_bad (s : Fin (∑ i, m i) → ℂ) (σ : Equiv.Perm (Fin (∑ i, m i))) (hS : ∀ a b, ∀ x ∈ S, E a b x ∈ S)
    (h0 : ∀ a b, blockOfIndex₂ m a < blockOfIndex₂ m b → ∀ x ∈ S, res (E a b x) = 0)
    (h1 : ∀ a b, blockOfIndex₂ m a = blockOfIndex₂ m b → ∀ x ∈ S, res x = 0 → res (E a b x) = 0)
    (x : W) (hx : x ∈ S) (L : List (Fin (∑ i, m i))) (hL : L.Pairwise (· > ·))
    (hd : ∀ d, d ∉ L → blockOfIndex₂ m (σ d) = blockOfIndex₂ m d) (hb : ¬ ∀ c, blockOfIndex₂ m (σ c) = blockOfIndex₂ m c) :
    res ((L.map (T E s σ)).prod x) = 0 := by
  induction L with
  | nil => exact absurd (fun c => hd c (by simp)) hb
  | cons c L ih =>
    have hy := T_mem S E s σ hS L x hx
    obtain ⟨hc, hL'⟩ := List.pairwise_cons.1 hL
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    by_cases e : blockOfIndex₂ m (σ c) = blockOfIndex₂ m c
    · have := ih hL' fun d h => by
        by_cases dc : d = c
        · rw [dc, e]
        · exact hd d (by simp [dc, h])
      have h2 := h1 _ _ e _ hy this
      unfold T at h2 this ⊢
      split_ifs <;> simp [Module.algebraMap_end_apply, h2, this]
    · have lt : blockOfIndex₂ m (σ c) < blockOfIndex₂ m c := by
        by_contra h
        have h' : blockOfIndex₂ m c < blockOfIndex₂ m (σ c) := lt_of_le_of_ne (not_lt.1 h) (Ne.symm e)
        have k : ∀ d ∈ Finset.univ.filter (fun d => blockOfIndex₂ m c < blockOfIndex₂ m d),
            σ d ∈ Finset.univ.filter (fun d => blockOfIndex₂ m c < blockOfIndex₂ m d) := by
          intro d hd'
          have q := (Finset.mem_filter.1 hd').2
          have q' := blk_lt q
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          rw [hd d fun mm => ?_]
          · exact q
          · rcases List.mem_cons.1 mm with mm | mm
            · exact q'.ne' mm
            · exact absurd (hc _ mm) (not_lt.2 q'.le)
        have := Equiv.Perm.perm_symm_on_of_perm_on_finset k (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
        rw [Equiv.symm_apply_apply] at this
        exact lt_irrefl _ (Finset.mem_filter.1 this).2
      have ne : σ c ≠ c := fun q => e (by rw [q])
      have t : T E s σ c ((L.map (T E s σ)).prod x) = E (σ c) c ((L.map (T E s σ)).prod x) := by
        simp [T, ne]
      rw [t, h0 _ _ lt _ hy]
variable {A : Fin r → Type} [∀ i, Ring (A i)] [∀ i, Algebra ℂ (A i)] (Ei : ∀ i, Fin (m i) → Fin (m i) → A i)
  (lam : U →ₗ[ℂ] V) (mm : MultilinearMap ℂ A (Module.End ℂ U))
theorem res_good (s : Fin (∑ i, m i) → ℂ) (σ : Equiv.Perm (Fin (∑ i, m i))) (hS : ∀ a b, ∀ x ∈ S, E a b x ∈ S)
    (m1 : mm 1 = 1) (m2 : ∀ a b, mm (a * b) = mm a * mm b) (t : ∀ i, Fin (m i) → A i)
    (h : ∀ p : BlockSigmaIndex m, ∀ x ∈ S, ∀ y, res x = lam y → res (T E s σ (blockSigmaEquiv m p) x) = lam (mm (Pi.mulSingle p.1 (t p.1 p.2)) y))
    (x : W) (hx : x ∈ S) (y : U) (e : res x = lam y) (L : List (BlockSigmaIndex m)) :
    res (((L.map (blockSigmaEquiv m)).map (T E s σ)).prod x) =
      lam (mm (L.map fun p => (Pi.mulSingle p.1 (t p.1 p.2) : ∀ i, A i)).prod y) := by
  induction L with
  | nil => simpa [m1] using e
  | cons c L ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, m2]
    exact h c _ (T_mem S E s σ hS _ x hx) _ ih
theorem mm_mulSingle_add_algebraMap (m1 : mm 1 = 1) (i : Fin r) (a : A i) (z : ℂ) :
    mm (Pi.mulSingle i (a + algebraMap ℂ _ z)) = mm (Pi.mulSingle i a) + z • 1 := by
  have e : (Function.update (1 : ∀ i, A i) i 1) = 1 := Function.update_eq_self i _
  show mm (Function.update 1 i _) = mm (Function.update 1 i _) + _
  rw [mm.map_update_add, Algebra.algebraMap_eq_smul_one, mm.map_update_smul, e, m1]
theorem reversedDet_eq_sum_prod {n : ℕ} {B : Type} [Ring B] [Algebra ℂ B] (F : Fin n → Fin n → B) (z : ℂ) : capelliReversedDet F z =
    ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) • (((List.finRange n).map Fin.rev).map fun c =>
      F (σ c) c + if σ c = c then algebraMap ℂ B (z - ((n : ℂ) - 1) / 2 + c.val) else 0).prod := by
  unfold capelliReversedDet
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [List.map_map]
  congr 2
  refine List.map_congr_left fun b _ => ?_
  have h2 : b.rev.val + b.val + 1 = n := by simp [Fin.val_rev]; omega
  have h3 : ((b.rev.val : ℕ) : ℂ) + (b.val : ℂ) + 1 = n := by exact_mod_cast h2
  have : z + ((n : ℂ) - 1) / 2 - b.val = z - ((n : ℂ) - 1) / 2 + b.rev.val := by linear_combination -h3
  simp only [Function.comp, this]
theorem shift (i : Fin r) (a : Fin (m i)) (z : ℂ) :
    (AutomorphicRepresentation.rho m i : ℂ) + (z - (((∑ i, m i : ℕ) : ℂ) - 1) / 2 + (blockSigmaEquiv m ⟨i, a⟩).val) = z - ((m i : ℂ) - 1) / 2 + a.val := by
  rw [sig_val]
  conv_lhs => rw [tot_eq i]
  simp only [AutomorphicRepresentation.rho]
  push_cast
  ring
theorem restrict_reversedDet_eq_prod_blocks (hS : ∀ a b, ∀ x ∈ S, E a b x ∈ S)
    (h0 : ∀ a b, blockOfIndex₂ m a < blockOfIndex₂ m b → ∀ x ∈ S, res (E a b x) = 0)
    (m1 : mm 1 = 1) (m2 : ∀ a b, mm (a * b) = mm a * mm b)
    (h1 : ∀ i a b, ∀ x ∈ S, ∀ y, res x = lam y → res (E (blockSigmaEquiv m ⟨i, a⟩) (blockSigmaEquiv m ⟨i, b⟩) x) =
      lam (mm (Pi.mulSingle i (Ei i a b)) y) + (if a = b then (AutomorphicRepresentation.rho m i : ℂ) else 0) • lam y)
    (z : ℂ) (x : W) (hx : x ∈ S) (y : U) (e : res x = lam y) :
    res (capelliReversedDet E z x) = lam (mm (fun i => capelliReversedDet (Ei i) z) y) := by
  let s : Fin (∑ i, m i) → ℂ := fun c => z - (((∑ i, m i : ℕ) : ℂ) - 1) / 2 + c.val
  let t : (∀ i, Equiv.Perm (Fin (m i))) → ∀ i, Fin (m i) → A i := fun τ i c =>
    Ei i (τ i c) c + if τ i c = c then algebraMap ℂ _ (z - ((m i : ℂ) - 1) / 2 + c.val) else 0
  have hc : (List.finRange (∑ i, m i)).map Fin.rev = (cols m).map (blockSigmaEquiv m) := by
    rw [cols, List.map_map (g := blockSigmaEquiv m)]; simp
  have good : ∀ τ, res ((((List.finRange _).map Fin.rev).map (T E s (bPerm τ))).prod x) =
      lam (mm (fun i => (((List.finRange (m i)).map Fin.rev).map (t τ i)).prod) y) := by
    intro τ
    rw [hc, ← prod_cols]
    refine res_good res S E lam mm s _ hS m1 m2 (t τ) (fun ⟨i, a⟩ x hx y e => ?_) x hx y e _
    have q := h1 i (τ i a) a x hx y e
    unfold T
    rw [bPerm_ap]
    by_cases c : τ i a = a
    · simp only [t, c, if_true] at q ⊢
      rw [mm_mulSingle_add_algebraMap mm m1, ← shift i a z]
      simp only [LinearMap.add_apply, Module.algebraMap_end_apply, map_add, map_smul, q, e, LinearMap.smul_apply,
        Module.End.one_apply, s, add_smul, add_assoc]
    · have c' : ¬ blockSigmaEquiv m ⟨i, τ i a⟩ = blockSigmaEquiv m ⟨i, a⟩ := by simpa using c
      simp only [t, c, c', if_false, add_zero, zero_smul] at q ⊢
      exact q
  have r1 : res (capelliReversedDet E z x) = ∑ σ : Equiv.Perm _, (σ.sign : ℤ) •
      res ((((List.finRange _).map Fin.rev).map (T E s σ)).prod x) := by
    rw [reversedDet_eq_sum_prod, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun σ _ => by rw [LinearMap.smul_apply, map_zsmul]; rfl
  have r2 : mm (fun i => capelliReversedDet (Ei i) z) = ∑ τ : ∀ i, Equiv.Perm (Fin (m i)), ((bPerm τ).sign : ℤ) •
      mm fun i => (((List.finRange (m i)).map Fin.rev).map (t τ i)).prod := by
    simp only [reversedDet_eq_sum_prod]
    rw [mm.map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [← Int.cast_smul_eq_zsmul ℂ]
    rw [mm.map_smul_univ, bPerm_sign]
    congr 1
    push_cast
    rfl
  rw [r1, r2, LinearMap.sum_apply, map_sum]
  refine (Fintype.sum_of_injective bPerm bPerm_inj _ _ (fun σ hσ => ?_) fun τ => ?_).symm
  · rw [res_bad res S E s σ hS h0 (fun a b q x hx e => ?_) x hx _ (pairwise_gt_map_rev_finRange _) (fun d h => absurd (rev_mem d) h)
      fun q => hσ (bPerm_range σ q), smul_zero]
    obtain ⟨⟨i, a⟩, rfl⟩ := (blockSigmaEquiv m).surjective a
    obtain ⟨⟨j, b⟩, rfl⟩ := (blockSigmaEquiv m).surjective b
    simp only [blockOfIndex₂, Equiv.symm_apply_apply] at q
    subst q
    simpa using h1 i a b x hx 0 (by simpa using e)
  · rw [good, LinearMap.smul_apply, map_zsmul]
end ev
end IsobaricSumTheory.CapelliDeterminantNilradical
end
end
section
open Matrix Complex
open scoped TensorProduct
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace IsobaricSumTheory.InducedCapelliEigenvalue
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.Loc (expG_val expG_zero hasDerivAt_lD_of_smoothG)
open RamanujanSelberg IsobaricSumTheory.CapelliDeterminantNilradical
open AutomorphicRepresentation (HasLeviBlocks rho prods)
variable {𝕜 : Type} [RCLike 𝕜] {r : ℕ} {m : Fin r → ℕ}
theorem lev_one {A : Type} [CommRing A] : HasLeviBlocks (1 : GL (Fin (∑ i, m i)) A) (1 : ∀ i, GL (Fin (m i)) A) :=
  ⟨blockTriangular_one, fun i a b => by simp [one_apply]⟩
theorem lev_N {a b : Fin (∑ i, m i)} (h : blockOfIndex₂ m a < blockOfIndex₂ m b) (z : 𝕜) (t : ℝ) :
    HasLeviBlocks (matrixExpGL (single a b z) t) (1 : ∀ i, GL (Fin (m i)) 𝕜) := by
  have ne : a ≠ b := by rintro rfl; exact h.false
  refine ⟨fun x y e => ?_, fun i x y => ?_⟩
  · rw [AutomorphicRepresentationsGL.ArchimedeanBaseChange.exp_s, if_neg ne, Matrix.add_apply, one_apply_ne (by rintro rfl; exact e.false),
      single_apply_of_ne _ _ _ _ _ (by rintro ⟨rfl, rfl⟩; exact (h.trans e).false), add_zero]
  · rw [AutomorphicRepresentationsGL.ArchimedeanBaseChange.exp_s, if_neg ne, Matrix.add_apply, single_apply_of_ne _ _ _ _ _ (by
      rintro ⟨e1, e2⟩; subst e1 e2; simp [blockOfIndex₂] at h)]
    simp [one_apply]
theorem lev_L (i : Fin r) (a b : Fin (m i)) (z : 𝕜) (t : ℝ) :
    HasLeviBlocks (matrixExpGL (single (blockSigmaEquiv m ⟨i, a⟩) (blockSigmaEquiv m ⟨i, b⟩) z) t) (Pi.mulSingle i (matrixExpGL (single a b z) t)) := by
  refine ⟨fun x y e => ?_, fun l x y => ?_⟩
  · rw [AutomorphicRepresentationsGL.ArchimedeanBaseChange.exp_s, Matrix.add_apply, one_apply_ne (by rintro rfl; exact e.false),
      single_apply_of_ne _ _ _ _ _ (by rintro ⟨e1, e2⟩; subst e1 e2; simp at e), add_zero]
  · by_cases hl : l = i
    · subst hl
      simp [AutomorphicRepresentationsGL.ArchimedeanBaseChange.exp_s, one_apply, single_apply]
    · rw [Pi.mulSingle_eq_of_ne hl, AutomorphicRepresentationsGL.ArchimedeanBaseChange.exp_s, Matrix.add_apply, single_apply_of_ne _ _ _ _ _ (by
        rintro ⟨e1, e2⟩; simp at e1; exact hl e1.1.symm)]
      simp [one_apply]
end IsobaricSumTheory.InducedCapelliEigenvalue
end
end
section
open NumberField Matrix Complex
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace IsobaricSumTheory.InducedInfinitesimalCharacter
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.Loc (expG_val smoothG_rightTranslate)
open RamanujanSelberg (GK GLFin SquareMatrix₇ capelli SmoothAt InfAt cj)
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI)
open SymplecticTransfer (rt)
open IsobaricSumTheory.InducedCapelliEigenvalue IsobaricSumTheory.CapC1 IsobaricSumTheory.CapC2
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} {m : Fin r → ℕ} {𝕜 : Type} [RCLike 𝕜]
theorem det_d (a : Fin n) (c : 𝕜) (t : ℝ) : (matrixExpGL (single a a c) t).val.det = NormedSpace.exp ((t : 𝕜) * c) := by
  rw [expG_val, smul_single, ← diagonal_single, Matrix.exp_diagonal, det_diagonal, Finset.prod_eq_single a
    (fun b _ e => by simp [Pi.coe_exp, e]) (by simp), Pi.coe_exp, Pi.single_eq_same, smul_eq_mul]
theorem det_nrm (hx : ∀ z : 𝕜, ‖NormedSpace.exp z‖ = Real.exp (RCLike.re z)) (a b : Fin n) (c : 𝕜) (t : ℝ) :
    ‖(matrixExpGL (single a b c) t).val.det‖ = Real.exp (t * if a = b then RCLike.re c else 0) := by
  by_cases q : a = b
  · subst q; simp [det_d, hx]
  · have : (matrixExpGL (single a b c) t).val.det = 1 := by
      rw [AutomorphicRepresentationsGL.ArchimedeanBaseChange.exp_s, if_neg q]; exact det_transvection_of_ne a b q _
    simp [this, q]
theorem nrm_R (z : ℝ) : ‖NormedSpace.exp z‖ = Real.exp (RCLike.re z) := by
  rw [← Real.exp_eq_exp_ℝ]; simp
theorem nrm_C (z : ℂ) : ‖NormedSpace.exp z‖ = Real.exp (RCLike.re z) := by
  rw [← Complex.exp_eq_exp_ℂ, Complex.norm_exp]; rfl
theorem ab_fin (h : RankinSelbergTheory.ArchimedeanGL₃ K n) : abI (adelicDet ((h, 1) : GK K n)) =
    (∏ w, |(h.1 w).val.det|) * ∏ w, ‖(h.2 w).val.det‖ ^ 2 := by
  have : ∀ v, ‖ev v (adelicDet ((h, 1) : GK K n)).2.val‖ = 1 := fun v => by simp [adelicDet]
  simp only [abI, this, finprod_one, mul_one]
  rfl
theorem ab_R (w : RP K) (h : GLFin n ℝ) : abI (adelicDet (jR w h : GK K n)) = ‖h.val.det‖ ^ Module.finrank ℝ ℝ := by
  show abI (adelicDet ((((Pi.mulSingle w h, 1) : RankinSelbergTheory.ArchimedeanGL₃ K n), 1) : GK K n)) = _
  rw [ab_fin, Real.norm_eq_abs, Finset.prod_eq_single w (fun v _ e => by simp [Pi.mulSingle_eq_of_ne e]) (by simp)]
  simp
theorem ab_C (w : CP K) (h : GLFin n ℂ) : abI (adelicDet (jC w h : GK K n)) = ‖h.val.det‖ ^ Module.finrank ℝ ℂ := by
  show abI (adelicDet ((((1, Pi.mulSingle w h) : RankinSelbergTheory.ArchimedeanGL₃ K n), 1) : GK K n)) = _
  rw [ab_fin, Finset.prod_eq_single w (fun v _ e => by simp [Pi.mulSingle_eq_of_ne e]) (by simp)]
  simp
theorem ab_J (w : CP K) (h : GLFin n ℂ) :
    abI (adelicDet ((jC w).comp (cj n) h : GK K n)) = ‖h.val.det‖ ^ Module.finrank ℝ ℂ := by
  rw [MonoidHom.comp_apply, ab_C]
  have : (cj n h).val = (starRingEnd ℂ).mapMatrix h.val := rfl
  rw [this, ← RingHom.map_det, RCLike.norm_conj]
theorem levi_mulSingle {ι A : Type} {_ : DecidableEq ι} [CommRing A] (w v : ι) {q : GL (Fin (∑ i, m i)) A} {l : ∀ i, GL (Fin (m i)) A} (h : HasLeviBlocks q l) :
    HasLeviBlocks (Pi.mulSingle (M := fun _ : ι => GL (Fin (∑ i, m i)) A) w q v)
      fun i => Pi.mulSingle (M := fun _ : ι => GL (Fin (m i)) A) w (l i) v := by
  by_cases e : v = w
  · subst e; simpa using h
  · simp only [Pi.mulSingle_eq_of_ne e]; exact lev_one
theorem lev_R (w : RP K) (q : GLFin (∑ i, m i) ℝ) (l) (h : HasLeviBlocks q l) : HasAdelicLeviComponent (jR w q) fun i => jR w (l i) :=
  ⟨fun v => levi_mulSingle w v h, fun v => lev_one, lev_one⟩
theorem lev_C (w : CP K) (q : GLFin (∑ i, m i) ℂ) (l) (h : HasLeviBlocks q l) : HasAdelicLeviComponent (jC w q) fun i => jC w (l i) :=
  ⟨fun v => lev_one, fun v => levi_mulSingle w v h, lev_one⟩
theorem lev_J (w : CP K) (q : GLFin (∑ i, m i) ℂ) (l) (h : HasLeviBlocks q l) :
    HasAdelicLeviComponent ((jC w).comp (cj _) q) fun i => (jC w).comp (cj _) (l i) := by
  refine lev_C w (cj _ q) (fun i => cj _ (l i)) ⟨fun a b e => ?_, fun i a b => ?_⟩
  · show starRingEnd ℂ (q.val a b) = 0
    rw [h.1 e, map_zero]
  · show starRingEnd ℂ (q.val _ _) = starRingEnd ℂ _
    rw [h.2]
end IsobaricSumTheory.InducedInfinitesimalCharacter
end
end
