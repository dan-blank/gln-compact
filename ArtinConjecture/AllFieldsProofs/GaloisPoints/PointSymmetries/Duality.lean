import ArtinConjecture.AllFields.GaloisPoints.FreePoints
import ArtinConjecture.AllFieldsProofs.GaloisPoints.PointSymmetries.Conjugation

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YSymm
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA Finset Matrix IsLocalRing TrivSqZeroExt
variable {n : ℕ} {R : Type} [CommRing R] (t : Fin n → R) {s : Bool}

theorem exists_dual [IsCNL R] : IsCNL (TrivSqZeroExt R R) ∧ IsLocalHom (inlHom R R) ∧
    IsLocalHom (fstHom R R R).toRingHom := by
  have : IsLocalRing (TrivSqZeroExt R R) := .of_isUnit_or_isUnit_one_sub_self fun x => by
    simpa [isUnit_iff_isUnit_fst] using isUnit_or_isUnit_one_sub_self x.fst
  have hl : IsLocalHom (inlHom R R) := ⟨fun a h => by simpa [isUnit_iff_isUnit_fst] using h⟩
  refine ⟨isCNL_of_finite_of_isLocalRing (inlHom R R) ?_, hl, ⟨fun a h => by simpa [isUnit_iff_isUnit_fst] using h⟩⟩
  exact RingHom.finite_algebraMap.2 (inferInstanceAs (Module.Finite R (R × R)) : Module.Finite R (TrivSqZeroExt R R))

theorem snd_twistedMul (X Z : Mat n (TrivSqZeroExt R R)) :
    (triangularAlgebraMul (inl ∘ t) X Z).map snd = triangularAlgebraMul t (X.map fst) (Z.map snd) + triangularAlgebraMul t (X.map snd) (Z.map fst) := by
  ext i k
  simp only [Matrix.map_apply, Matrix.add_apply, orderMul_apply, snd_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [← show (inlHom R R) (cst t i m k) = cst (inl ∘ t) i m k from map_cst t (inlHom R R) i m k]
  simp

theorem fst_twistedMul (X Z : Mat n (TrivSqZeroExt R R)) :
    (triangularAlgebraMul (inl ∘ t) X Z).map fst = triangularAlgebraMul t (X.map fst) (Z.map fst) :=
  (map_orderMul (inl ∘ t) (fstHom R R R).toRingHom X Z).trans (by congr 1)

theorem snd_inl_map (X : Mat n R) : (X.map (inl : R → TrivSqZeroExt R R)).map snd = 0 := by ext; simp
theorem fst_inl_map (X : Mat n R) : (X.map (inl : R → TrivSqZeroExt R R)).map fst = X := by ext; simp

section root
variable (j : Fin n) {i k : Fin (n + 1)}

theorem cst_btw (hik : if s then i = j.castSucc ∧ k = j.succ else i = j.succ ∧ k = j.castSucc) :
    cst t i k i = t j ∧ cst t k i k = t j := by
  constructor <;> (rw [cst, prod_eq_single j (fun a _ h => if_neg (by
      have : a.1 ≠ j.1 := fun e => h (Fin.ext e)
      cases s <;> simp at hik <;> obtain ⟨rfl, rfl⟩ := hik <;> simp <;> omega)) (by simp), if_pos (by
      cases s <;> simp at hik <;> obtain ⟨rfl, rfl⟩ := hik <;> simp)])

theorem root_single_uni (hik : if s then i = j.castSucc ∧ k = j.succ else i = j.succ ∧ k = j.castSucc) (r : R) :
    IsUni (!s) (1 + r • single k i (1 : R) : Mat n R) := by
  refine ⟨fun a c o => ?_, fun a => ?_⟩
  · cases s <;> simp at hik <;> obtain ⟨rfl, rfl⟩ := hik <;> simp [Out] at o <;>
      simp [one_apply, single_apply, Fin.ext_iff] <;> (repeat' split_ifs) <;> simp_all <;> omega
  · cases s <;> simp at hik <;> obtain ⟨rfl, rfl⟩ := hik <;>
      simp [single_apply, Fin.ext_iff] <;> omega

theorem orderMul_single (y : Mat n R) (a c : Fin (n + 1)) (k i : Fin (n + 1)) :
    triangularAlgebraMul t y (single k i 1) a c = (if i = c then cst t a k i * y a k else 0) ∧
      triangularAlgebraMul t (single k i 1) y a c = if k = a then cst t k i c * y i c else 0 := by
  constructor <;> split_ifs with h <;> simp [orderMul_apply, single_apply, h]

theorem root_conj (hik : if s then i = j.castSucc ∧ k = j.succ else i = j.succ ∧ k = j.castSucc) (r : R) {y : Mat n R}
    (hy : y ∈ tri n R s) (hd : y i i = y k k) (hr : r * r * y i k = 0) :
    triangularAlgebraMul t (triangularAlgebraMul t (uinv t (1 + r • single k i (1 : R))) y) (1 + r • single k i (1 : R)) ∈ tri n R s ∧
    ∀ a, triangularAlgebraMul t (triangularAlgebraMul t (uinv t (1 + r • single k i (1 : R))) y) (1 + r • single k i (1 : R)) a a =
      y a a + (if a = i then r * t j * y i k else 0) - if a = k then r * t j * y i k else 0 := by
  obtain ⟨ci, ck⟩ := cst_btw t j hik
  have ne : i ≠ k := by cases s <;> simp at hik <;> obtain ⟨rfl, rfl⟩ := hik <;> simp [Fin.ext_iff]
  have EE : triangularAlgebraMul t (single k i (1 : R)) (single k i 1) = 0 := by
    ext a c; rw [(orderMul_single t _ a c k i).1]; simp [ne]
  have inv : uinv t (1 + r • single k i (1 : R)) = 1 - r • single k i 1 := by
    have h1 : triangularAlgebraMul t (1 + r • single k i (1 : R)) (1 - r • single k i 1) = 1 := by
      rw [sub_eq_add_neg, ← neg_smul]
      simp only [orderMul_add, add_orderMul, orderMul_one, one_orderMul, smul_orderMul, orderMul_smul, EE, smul_zero, add_zero]
      rw [neg_smul]; abel
    have h2 := congrArg El.y ((root_single_uni j hik r).uinv t).2.1
    simp only [groupMul_y_eq_algebraMul, El.one_y] at h2
    have := orderMul_assoc t (uinv t (1 + r • single k i (1 : R))) (1 + r • single k i (1 : R)) (1 - r • single k i 1)
    rw [h2, h1, one_orderMul, orderMul_one] at this
    exact this.symm
  have eq (a c) : triangularAlgebraMul t (triangularAlgebraMul t (uinv t (1 + r • single k i (1 : R))) y) (1 + r • single k i (1 : R)) a c =
      y a c + r * (if i = c then cst t a k i * y a k else 0) - r * (if k = a then cst t k i c * y i c else 0) := by
    have hz : r * r * triangularAlgebraMul t (single k i (1 : R)) y a k = 0 := by
      rw [(orderMul_single t y a k k i).2]; split_ifs
      · linear_combination cst t k i k * hr
      · simp
    rw [inv, sub_eq_add_neg, ← neg_smul]
    simp only [orderMul_add, add_orderMul, smul_orderMul, orderMul_smul, one_orderMul, orderMul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      (orderMul_single t _ a c k i).1, (orderMul_single t y a c k i).2]
    split_ifs <;> first | ring1 | (linear_combination (-cst t a k i) * hz)
  refine ⟨fun a c o => ?_, fun a => ?_⟩
  · rw [eq, hy a c o]
    by_cases h1 : i = c
    · subst h1
      by_cases h2 : k = a
      · subst h2; simp [hd]
      · have : y a k = 0 := hy a k (by
          cases s <;> simp at hik <;> obtain ⟨rfl, rfl⟩ := hik <;> simp [Out, Fin.lt_def, Fin.ext_iff] at * <;> omega)
        simp [h2, this]
    · by_cases h2 : k = a
      · subst h2
        have : y i c = 0 := hy i c (by
          cases s <;> simp at hik <;> obtain ⟨rfl, rfl⟩ := hik <;> simp [Out, Fin.lt_def, Fin.ext_iff] at * <;> omega)
        simp [h1, this]
      · simp [h1, h2]
  · rw [eq]
    rcases eq_or_ne a i with rfl | h1
    · simp [ne, Ne.symm ne, ci]; ring
    rcases eq_or_ne a k with rfl | h2
    · simp [ne, h1, ck]; ring
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

theorem root_conj_e (hik : if s then i = j.castSucc ∧ k = j.succ else i = j.succ ∧ k = j.castSucc) (r : R) {y : Mat n R}
    (hy : y ∈ tri n R s) (hd : y i i = y k k) (hz : y i k = 0) :
    (unipotentConj t (1 + r • single k i (1 : R)) (⟨y, 0⟩ : El n R)).e = 0 := by
  let f := MvPolynomial.counit R
  have X (r : R) : f (MvPolynomial.X r) = r := by simp [f]
  let yD : Mat n (MvPolynomial R ℤ) := .of fun a c =>
    if Out s a c ∨ (a = i ∧ c = k) then 0 else if a = k ∧ c = k then MvPolynomial.X (y i i) else MvPolynomial.X (y a c)
  let tD : Fin n → MvPolynomial R ℤ := fun a => MvPolynomial.X (t a)
  let u : Mat n (MvPolynomial R ℤ) := 1 + (MvPolynomial.X r : MvPolynomial R ℤ) • single k i (1 : MvPolynomial R ℤ)
  have ne : i ≠ k := by cases s <;> simp at hik <;> obtain ⟨rfl, rfl⟩ := hik <;> simp [Fin.ext_iff]
  have oi (a : Fin (n + 1)) : ¬ Out s a a := by cases s <;> simp [Out]
  have hyD : yD ∈ tri n _ s := fun a c o => by simp [yD, o]
  have hdD : yD i i = yD k k := by simp [yD, oi, ne, Ne.symm ne]
  have hzD : yD i k = 0 := by simp [yD]
  have key : (unipotentConj tD u (⟨yD, 0⟩ : El n (MvPolynomial R ℤ))).e = 0 := funext fun l => by
    obtain ⟨z1, z2⟩ := root_conj tD j hik (MvPolynomial.X r) hyD hdD (by simp [hzD])
    have := (root_single_uni (R := MvPolynomial R ℤ) j hik (MvPolynomial.X r)).a_unipotentConj tD (⟨yD, 0⟩ : El n (MvPolynomial R ℤ))
    have := congrFun this l
    have hm : minor tD l (unipotentConj tD u (⟨yD, 0⟩ : El n (MvPolynomial R ℤ))).y = minor tD l yD := by
      rw [show (unipotentConj tD u (⟨yD, 0⟩ : El n (MvPolynomial R ℤ))).y = triangularAlgebraMul tD (triangularAlgebraMul tD (uinv tD u) yD) u from rfl,
        minor_tri tD z1, minor_tri tD hyD]
      simp only [z2, hzD, mul_zero, ite_self, add_zero, sub_zero]
    simp only [El.a, u] at this hm ⊢
    rw [hm] at this
    simpa [tD, MvPolynomial.X_ne_zero] using this
  have et : f ∘ tD = t := funext fun _ => X _
  have eu : u.map f = 1 + r • single k i (1 : R) := by
    ext a c; simp [u, X, one_apply, single_apply, apply_ite f]
  have ey : yD.map f = y := by
    ext a c
    simp only [yD, Matrix.map_apply, Matrix.of_apply]
    split_ifs with h1 h2
    · rcases h1 with o | ⟨rfl, rfl⟩
      · simp [hy a c o]
      · simp [hz]
    · obtain ⟨rfl, rfl⟩ := h2; rw [X, hd]
    · rw [X]
  have h0 : El.map f (⟨yD, 0⟩ : El n (MvPolynomial R ℤ)) = ⟨y, 0⟩ := El.ext ey (funext fun _ => by simp)
  have := congrArg El.e (map_uconj tD f u (⟨yD, 0⟩ : El n (MvPolynomial R ℤ)))
  rw [et, eu, h0] at this
  rw [← this]; funext l; simp [key]

theorem isUni_and_uconj_twistedMul {k₀ e : Mat n R} (hk : IsUni (!s) k₀) (he : IsUni (!s) e) (g : El n R) :
    IsUni (!s) (triangularAlgebraMul t k₀ e) ∧ unipotentConj t (triangularAlgebraMul t k₀ e) g = unipotentConj t e (unipotentConj t k₀ g) := by
  obtain ⟨m, md⟩ := triangularAlgebraMul_mem_triangular t hk.1 he.1
  have hu : IsUni (!s) (triangularAlgebraMul t k₀ e) := ⟨m, fun a => by rw [md, hk.2, he.2, one_mul]⟩
  refine ⟨hu, ?_⟩
  obtain ⟨-, k1, k2⟩ := hk.uinv t
  obtain ⟨-, e1, e2⟩ := he.uinv t
  obtain ⟨-, u1, u2⟩ := hu.uinv t
  have p : groupLaw₂ t (⟨k₀, 0⟩ : El n R) ⟨e, 0⟩ = ⟨triangularAlgebraMul t k₀ e, 0⟩ :=
    El.ext rfl (funext fun l => by simp [groupLaw₂, defect_tri t hk.1 he.1])
  have q : (⟨uinv t (triangularAlgebraMul t k₀ e), 0⟩ : El n R) = groupLaw₂ t ⟨uinv t e, 0⟩ ⟨uinv t k₀, 0⟩ := by
    rw [← groupMul_one t (⟨uinv t (triangularAlgebraMul t k₀ e), 0⟩ : El n R), ← k2, ← groupMul_one t (⟨k₀, 0⟩ : El n R), ← e2, ← groupMul_assoc t _ _ ⟨uinv t e, 0⟩,
      p, groupMul_assoc t _ (⟨uinv t e, 0⟩ : El n R), ← groupMul_assoc, u1, one_groupMul]
  rw [unipotentConj, unipotentConj, unipotentConj, q, ← p]
  simp only [groupMul_assoc]

end root

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : Frame F} {S : F.Lev}

open Classical in
theorem exists_flagVec (α : Root F n) (f : Y n b S →+* R) (hf : (upt n b S).rootIdeal α ≤ RingHom.ker f) :
    let P := upt n b S
    ∃ d ∈ Der f ∅, P.map d = ⟨0, fun _ => ⟨0, 0⟩, Pi.single α.v (triangularAlgebraMul (P.map f).t ((P.map f).k α.v) (Matrix.single α.k α.i 1)), 0⟩ ∧
      ∀ g ∈ Dec α.v, ∀ i, d (P.δ α.v i g) = rootVec α.i α.k i • f (P.t α.j * (P.loc α.v g).y α.i α.k) := by
  let P := upt n b S
  let ι : R →+* TrivSqZeroExt R R := inlHom R R
  let _ : Algebra (Y n b S) (TrivSqZeroExt R R) := (ι.comp f).toAlgebra
  let P0 := P.map (ι.comp f)
  have h0 : IsPt b S (Y n b S) P0 := (isLocPt_universalPoint n b S).toIsPt.map (.id _) le_rfl (ι.comp f) fun _ => rfl
  let r : TrivSqZeroExt R R := inr 1
  let e : Mat n (TrivSqZeroExt R R) := 1 + r • single α.k α.i 1
  let K : F.Prime → Mat n (TrivSqZeroExt R R) := Function.update P0.k α.v (triangularAlgebraMul P0.t (P0.k α.v) e)
  let P' : GPt F n (TrivSqZeroExt R R) := ⟨P0.t, P0.x, K, P0.η⟩
  have hik : if up α.v then α.i = α.j.castSucc ∧ α.k = α.j.succ else α.i = α.j.succ ∧ α.k = α.j.castSucc := by
    cases h : up α.v <;> simp [Root.i, Root.k, h]
  have ne : α.i ≠ α.k := by cases h : up α.v <;> simp [Root.i, Root.k, h, Fin.ext_iff]
  have he : IsUni (!up α.v) e := root_single_uni α.j hik r
  have hl (g) : P'.loc α.v g = unipotentConj P0.t e (P0.loc α.v g) := by
    show unipotentConj P0.t (K α.v) (P0.x g) = _
    rw [show K α.v = triangularAlgebraMul P0.t (P0.k α.v) e from Function.update_self ..]
    exact (isUni_and_uconj_twistedMul P0.t (h0.uni α.v) he _).2
  have hl' (v) (h : v ≠ α.v) (g) : P'.loc v g = P0.loc v g := by
    show unipotentConj P0.t (K v) _ = _
    rw [show K v = P0.k v from Function.update_of_ne h ..]; rfl
  have hrr : r * r = 0 := inr_mul_inr _ _ _
  have hP0 (v g) : P0.loc v g = (P.loc v g).map (ι.comp f) := GPt.loc_map P (ι.comp f) v g
  have hd (g) (d : g ∈ Dec α.v) : (P0.loc α.v g).y α.i α.i = (P0.loc α.v g).y α.k α.k := by
    have := hf (Ideal.subset_span (Or.inl ⟨g, d, rfl⟩) : P.δ α.v α.i g - P.δ α.v α.k g ∈ P.rootIdeal α)
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at this
    rw [hP0]; exact congrArg ι this
  have hc (g) (d : g ∈ Dec α.v) := root_conj P0.t α.j hik r (h0.tri α.v α.wild g d) (hd g d) (by simp [hrr])
  have hy (g) : (unipotentConj P0.t e (P0.loc α.v g)).y = triangularAlgebraMul P0.t (triangularAlgebraMul P0.t (uinv P0.t e) (P0.loc α.v g).y) e := rfl
  have hflag : IsFlagged S (Y n b S) P' := by
    refine { h0.toIsFlagged with uni := fun v => ?_, k_tame := fun v w => ?_, tri := fun v w g d => ?_, tors := fun v w g d => ?_ }
    · by_cases h : v = α.v
      · subst h
        show IsUni _ (K α.v)
        rw [show K α.v = triangularAlgebraMul P0.t (P0.k α.v) e from Function.update_self ..]
        exact (isUni_and_uconj_twistedMul P0.t (h0.uni α.v) he 1).1
      · show IsUni _ (K v); rw [show K v = P0.k v from Function.update_of_ne h ..]; exact h0.uni v
    · show K v = 1
      rw [show K v = P0.k v from Function.update_of_ne (show v ≠ α.v by rintro rfl; exact w α.wild) ..]; exact h0.k_tame v w
    · by_cases h : v = α.v
      · subst h; rw [hl, hy]; exact (hc g d).1
      · rw [hl' v h]; exact h0.tri v w g d
    · by_cases h : v = α.v
      · subst h
        obtain ⟨t1, t2⟩ := h0.tors α.v w g d
        have z : (P0.loc α.v g).y α.i α.k = 0 := by
          have := hf (Ideal.subset_span (Or.inr ⟨g, d, rfl⟩) : (P.loc α.v g).y α.i α.k ∈ P.rootIdeal α)
          rw [RingHom.mem_ker] at this
          rw [hP0]; exact (congrArg ι this).trans (map_zero ι)
        refine ⟨fun a => ?_, ?_⟩
        · rw [GPt.δ, hl, hy, (hc g d.1).2 a, z]; simpa [GPt.δ] using t1 a
        · rw [hl, show P0.loc α.v g = ⟨(P0.loc α.v g).y, 0⟩ from El.ext rfl t2]
          exact root_conj_e P0.t α.j hik r (h0.tri α.v w g d.1) (hd g d.1) z
      · simpa [GPt.δ, hl' v h] using h0.tors v w g d
  have hpt : IsPt b S (Y n b S) P' := { toIsFlagged := hflag, chart := h0.chart, η_zero := h0.η_zero }
  let π : TrivSqZeroExt R R →+* R := (fstHom R R R).toRingHom
  have hN : RingHom.ker π ≤ nilradical (TrivSqZeroExt R R) := fun x h =>
    mem_nilradical.2 (isNilpotent_iff_isNilpotent_fst.2 (by rw [show x.fst = 0 from h]; exact IsNilpotent.zero))
  have ek : (P'.k α.v) = triangularAlgebraMul P0.t (P0.k α.v) e := Function.update_self ..
  have e1 : e.map fst = (1 : Mat n R) := by ext; simp [e, r, one_apply, single_apply, apply_ite fst]
  have e2 : e.map snd = single α.k α.i (1 : R) := by ext; simp [e, r, one_apply, single_apply, apply_ite snd]
  have k1 : (P'.k α.v).map fst = (P.k α.v).map f := by
    rw [ek, show P0.t = inl ∘ (f ∘ P.t) from rfl, fst_twistedMul, e1, orderMul_one]; ext; simp [P0, ι]
  have k2 : (P'.k α.v).map snd = triangularAlgebraMul (f ∘ P.t) ((P.k α.v).map f) (single α.k α.i 1) := by
    rw [ek, show P0.t = inl ∘ (f ∘ P.t) from rfl, snd_twistedMul, e1, e2,
      show (P0.k α.v).map snd = 0 by ext; simp [P0, ι], zero_orderMul, add_zero,
      show (P0.k α.v).map fst = (P.k α.v).map f by ext; simp [P0, ι]]
  obtain ⟨φ, eφ, hφ⟩ := Y.exists_lift hpt hN fun c => by
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    cases c with
    | k v a l =>
      by_cases h : v = α.v
      · subst h; exact congrFun₂ k1 a l
      · show π (K v a l) = _; rw [show K v = P0.k v from Function.update_of_ne h ..]; rfl
    | _ => rfl
  have ff (y) : fst (φ y) = f y := by
    have := hφ y; rw [RingHom.mem_ker, map_sub, sub_eq_zero] at this; exact this
  refine ⟨fun y => snd (φ y), ⟨fun x y => by simp, fun x y => by simp [ff, mul_comm], fun _ h => h.elim⟩, ?_, fun g d a => ?_⟩
  · have ec (c) : φ (P.coord c) = P'.coord c := by rw [← eφ]; simp [P]
    refine Univ.ext_coord fun c => ?_
    rw [GPt.coord_map]
    show snd (φ (P.coord c)) = _
    rw [ec]
    cases c with
    | k v a l =>
      by_cases h : v = α.v
      · subst h; simpa [GPt.coord, P, GPt.map] using congrFun₂ k2 a l
      · show snd (K v a l) = _; rw [show K v = P0.k v from Function.update_of_ne h ..]; simp [GPt.coord, h, P0, ι]
    | _ => simp [GPt.coord, P', P0, ι]
  · show snd (φ (P.δ α.v a g)) = _
    rw [← GPt.δ_map, eφ, GPt.δ, hl, hy, (hc g d).2 a]
    have z (a c) : (P0.loc α.v g).y a c = inl (f ((P.loc α.v g).y a c)) := by rw [hP0]; rfl
    have zt : P0.t α.j = inl (f (P.t α.j)) := rfl
    simp only [z, zt, r, rootVec, Pi.sub_apply, Pi.single_apply, map_mul]
    rcases eq_or_ne a α.i with rfl | h1
    · simp [ne]; rfl
    rcases eq_or_ne a α.k with rfl | h2
    · simp [h1]; rfl
    · simp [h1, h2]

end ArtinAllFieldsProofs.YSymm
