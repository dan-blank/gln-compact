import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.FundamentalAnnulus
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk.BlockSummands
open FrobeniusEquationRadii
variable {p : ℕ} [Fact p.Prime] {K : PField p} {R n m T : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R]
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [TopologicalSpace T] {J J' : Ivl} {ρ : ContinuousWeilRep K R n} {s : ℝ}

abbrev ann (s : ℝ) (j : ℤ) : Ivl := about (s + j)
abbrev halfIntegerCircle (s : ℝ) (j : ℤ) : Ivl := .pure (s + j + 1 / 2)
scoped macro "ivl" : tactic => `(tactic| (refine And.intro ?_ ?_ <;> simp -failIfUnchanged [about, -Int.cast_le] <;> linarith))
theorem le_of (h : J.fst ≤ J'.fst ∧ J'.snd ≤ J.snd) : J' ≤ J := h
theorem lo (s : ℝ) (j : ℤ) : halfIntegerCircle s j ≤ ann s j := le_of (by ivl)
theorem hi (s : ℝ) (j : ℤ) : halfIntegerCircle s j ≤ ann s (j + 1) := le_of (by ivl)
theorem fits_ann {w : weil K} {j k : ℤ} (e : k = j + deg w.1) : Fits w (ann s k) (ann s j) := by subst e; ivl

theorem op_eq_iff (h) {x : n → Ann p R J} {y} : op ρ 1 J J' h x = y ↔ co x = co y :=
  ⟨fun e => by rw [← e, co_op], fun e => co_inj (by rwa [co_op])⟩
variable (ρ) in
theorem op_inj (h : J' ≤ J) : Function.Injective (op ρ 1 J J' (fits_one h)) := fun _ _ e => co_inj (by rwa [op_eq_iff, co_op] at e)
theorem periodRestrict_denseRange : DenseRange (rs (p := p) (R := R) (n := n) J) := DenseRange.piMap fun _ => Ann.dense_res

variable (J) in
def Lives (c : T → n → Tilt.basis p → R) : Prop := ∃ x : T → n → Ann p R J, Continuous x ∧ ∀ t, co (x t) = c t
theorem Lives.mono {c : T → n → Tilt.basis p → R} (h : Lives J c) (le : J' ≤ J) : Lives J' c :=
  h.elim fun _ h => ⟨_, (op (1 : ContinuousWeilRep (⊥ : PField p) R n) 1 J J' (fits_one le)).continuous.comp h.1, fun t => (co_op _ _).trans (h.2 t)⟩
theorem Lives.sup {c : T → n → Tilt.basis p → R} (h : Lives J c) (k : Lives J' c) : Lives (J ⊔ J') c := by
  obtain ⟨⟨x, cx, hx⟩, y, cy, hy⟩ := And.intro h k
  choose z a b using fun t i => AnnulusFontaineMap.exists_sup (x := x t i) (y := y t i) (congrFun₂ ((hx t).trans (hy t).symm) i)
  refine ⟨z, continuous_pi fun i => ?_, fun t => by rw [← hx]; ext; simp [co, ← a]⟩
  exact (AddMonoidHomClass.isometry_of_norm ((Ann.res le_sup_left).prod (Ann.res le_sup_right)) AnnulusFontaineMap.norm_sup).comp_continuous_iff.1
    ((((continuous_apply i).comp cx).prodMk ((continuous_apply i).comp cy)).congr fun t => (Prod.ext (a t i) (b t i)).symm)

theorem le_window {j k : ℤ} (h : s + j - 1 / 2 ≤ J.fst) (h' : J.snd ≤ s + k + 1 / 2) : J ≤ ann s j ⊔ ann s k :=
  le_of ⟨min_le_of_left_le h, le_max_of_le_right h'⟩

variable (ρ) in
theorem glue (x : ∀ j, T → n → Ann p R (ann s j)) (c : ∀ j, Continuous (x j))
    (h : ∀ j t, op ρ 1 _ _ (fits_one (hi s j)) (x (j + 1) t) = op ρ 1 _ _ (fits_one (lo s j)) (x j t)) :
    ∃ y : T → n → Per p R, Continuous y ∧ ∀ j t, rs _ (y t) = x j t := by
  simp only [op_eq_iff, co_op] at h
  have e (j t) : co (x j t) = co (x 0 t) := by
    have := Function.Periodic.int_mul_eq (f := fun j => co (x j t)) (c := 1) (h · t) j
    rwa [Int.cast_id, mul_one] at this
  have l (J : Ivl) : Lives J fun t => co (x 0 t) := (Lives.sup ⟨_, c ⌊J.fst - s⌋, e _⟩ ⟨_, c ⌈J.snd - s⌉, e _⟩).mono
    (le_window (by linarith [Int.floor_le (J.fst - s)]) (by linarith [Int.le_ceil (J.snd - s)]))
  choose z cz hz using l
  choose y hy using fun t i => Per.exists_of_compatible (z · t i) fun J J' k =>
    congrFun ((op_one (ρ := ρ) (fits_one k) _).symm.trans ((op_eq_iff _).2 ((hz J t).trans (hz J' t).symm))) i
  exact ⟨y, continuous_pi fun i => Per.isUniformEmbedding.isEmbedding.continuous_iff.2 (continuous_pi fun J =>
    ((continuous_apply i).comp (cz J)).congr fun t => (hy t i J).symm), fun j t => (funext (hy t · _)).trans (co_inj ((hz _ t).trans (e j t).symm))⟩

variable (ρ) in
def Prim (z : weil K → n → Per p R) (y : n → Ann p R J) : Prop := inertiaCoboundary₃ J ρ y = inertiaRestrict₂ J z
variable {z : weil K → n → Per p R} {y : n → Ann p R J} {w Φ : weil K} {x : Coh ρ} {t : Bool}

theorem prim_iff : Prim ρ z y ↔ ∀ g, op ρ (ofI g) J J (by ivl) y = rs J (z (ofI g)) + y :=
  funext_iff.trans (forall_congr' fun _ => sub_eq_iff_eq_add)
theorem prim_cob (x) : Prim ρ (cob ρ x) (rs J x) := prim_iff.2 fun g => by simp [cob_apply]
theorem inertiaRestrict_mem_inertiaCocycles (hz : z ∈ Z1 ρ) : inertiaRestrict₂ J z ∈ InertiaCocycles J ρ :=
  ⟨continuous_periodRestrict.comp (hz.1.comp ofI.continuous), fun v w => by simp [inertiaRestrict_eq, hz.2, inertiaTwist_eq_op]⟩
theorem cls_mem_dies_iff_exists_primitive (hz : z ∈ Z1 ρ) : cls ρ z ∈ inertiaTrivialClasses J ρ ↔ ∃ y : n → Ann p R J, Prim ρ z y := by
  refine ⟨fun ⟨c, ⟨y, hy⟩, e⟩ => ?_, fun h => ⟨⟨z, hz⟩, h, (cls_eq hz).symm⟩⟩
  obtain ⟨x, hx⟩ := (cls_eq_iff hz c.2).1 (e.symm.trans (cls_eq c.2).symm)
  exact ⟨rs J x + y, by rw [Prim, map_add, prim_cob x, hx, hy]; simp⟩
theorem Prim.op (h : Prim ρ z y) (hz : z ∈ Z1 ρ) (f : Fits w J J') : Prim ρ z (op ρ w J J' f y - rs J' (z w)) := prim_iff.2 fun g => by
  have e : w * ofI (cj w⁻¹ g) = ofI g * w := by simp [ofInertia_conj, ← mul_assoc]
  have a := congrArg (FrobeniusEquationRadii.op ρ w J J' f) (prim_iff.1 h (cj w⁻¹ g))
  have b := congrArg (fun v => rs J' (z v)) e
  simp only [hz.2, map_add] at b
  simp only [op_op, e, map_add, map_sub, op_periodRestrict] at a ⊢
  linear_combination a + b
theorem inertiaTrivialClasses_le (f : Fits w J J') : inertiaTrivialClasses J ρ ≤ inertiaTrivialClasses J' ρ := fun x h => by
  obtain ⟨z, hz, rfl⟩ := x.exists_cls
  obtain ⟨y, hy⟩ := (cls_mem_dies_iff_exists_primitive hz).1 h
  exact (cls_mem_dies_iff_exists_primitive hz).2 ⟨_, hy.op hz f⟩
theorem mem_pos : x ∈ pos ρ s t ↔ ∀ j : ℤ, j.bodd = t → x ∈ inertiaTrivialClasses (ann s j) ρ := by simp only [pos, Submodule.mem_iInf]
theorem exists_rep (hΦ : IsFrob Φ) (j : ℤ) : ∃ w : weil K, j + deg w.1 ∈ Set.Ico 0 (deg Φ.1) :=
  (existsUnique_add_zsmul_mem_Ico hΦ.1 j 0).exists.elim fun k h => ⟨Φ ^ k, by simpa using h⟩

variable (ρ) in
def rZ (h : J' ≤ J) : (inertia K → n → Ann p R J) →ₗ[R] inertia K → n → Ann p R J' := (op ρ 1 J J' (fits_one h)).toLinearMap.compLeft _
theorem rZ_apply_eq_op_one (h : J' ≤ J) (c g) : rZ ρ h c g = op ρ 1 J J' (fits_one h) (c g) := rfl
theorem rZ_coboundary_eq (h : J' ≤ J) : rZ ρ h (inertiaCoboundary₃ J ρ y) = inertiaCoboundary₃ J' ρ (op ρ 1 J J' (fits_one h) y) := funext fun g => by simp [rZ_apply_eq_op_one, inertiaCoboundary_apply, inertiaTwist_eq_op]
theorem rZ_mem_cocycles (h : J' ≤ J) {c} (hc : c ∈ InertiaCocycles J ρ) : rZ ρ h c ∈ InertiaCocycles J' ρ :=
  ⟨(op ρ 1 J J' (fits_one h)).continuous.comp hc.1, fun v w => by simp [rZ_apply_eq_op_one, hc.2, inertiaTwist_eq_op]⟩

theorem inertiaCoboundary_injective (h : Cut ρ s) {k : ℤ} (le : halfIntegerCircle s k ≤ J) : Function.Injective (inertiaCoboundary₃ J ρ) := fun _ _ e =>
  op_inj ρ le ((h k).1 (by rw [← rZ_coboundary_eq le, e, rZ_coboundary_eq]))
theorem Prim.op_eq (a : Prim ρ z y) {y' : n → Ann p R J'} (b : Prim ρ z y') (hz : z ∈ Z1 ρ) (h : Cut ρ s) {k : ℤ} (le : halfIntegerCircle s k ≤ J') (f : Fits w J J') :
    FrobeniusEquationRadii.op ρ w J J' f y = y' + rs J' (z w) := eq_add_of_sub_eq (inertiaCoboundary_injective h le (Eq.trans (a.op hz f) (Eq.symm b)))
theorem cob_inj (h : Cut ρ s) : Function.Injective (cob ρ) := fun x y e =>
  periodRestrict_injective (halfIntegerCircle s 0) ((h 0).1 (by rw [prim_cob x, prim_cob y, e]))

theorem eq_zero (h : Cut ρ s) (k : ∀ j, x ∈ inertiaTrivialClasses (ann s j) ρ) : x = 0 := by
  obtain ⟨z, hz, rfl⟩ := x.exists_cls
  choose y hy using fun j => (cls_mem_dies_iff_exists_primitive hz).1 (k j)
  obtain ⟨u, -, hu⟩ := glue ρ (fun j (_ : Unit) => y j) (fun _ => continuous_const) fun j _ => by
    obtain ⟨b, hb⟩ := (h j).2 (inertiaRestrict_mem_inertiaCocycles hz)
    rw [(hy _).op_eq hb hz h le_rfl, (hy _).op_eq hb hz h le_rfl]
  refine (cls_eq_zero hz).2 ⟨u (), funext fun w => periodRestrict_injective (ann s 0) ?_⟩
  rw [cob_apply, map_sub, ← op_periodRestrict (fits_ann rfl), hu, hu, (hy _).op_eq (hy 0) hz h (lo s 0), add_sub_cancel_left]

variable [FiniteDimensional ℚ_[p] K]
theorem exists_sup {I : Ivl} (a : Acyclic I ρ) (h : I ≤ J) (h' : I ≤ J') (e : I.snd = J.snd) (e' : I.fst = J'.fst) {c c'} (hc : c ∈ InertiaCocycles J ρ) (hc' : c' ∈ InertiaCocycles J' ρ) :
    ∃ z ∈ InertiaCocycles (J ⊔ J') ρ, ∃ y y', rZ ρ le_sup_left z = c + inertiaCoboundary₃ J ρ y ∧ rZ ρ le_sup_right z = c' + inertiaCoboundary₃ J' ρ y' := by
  obtain ⟨b, hb⟩ := a.2 (sub_mem (rZ_mem_cocycles h' hc') (rZ_mem_cocycles h hc))
  obtain ⟨y, y', rfl⟩ : ∃ y y', op ρ 1 _ _ (fits_one h) y - op ρ 1 _ _ (fits_one h') y' = b := by
    obtain ⟨l, r, k⟩ := Ann.exists_split (p := p) (R := R) h h' e e'
    exact ⟨fun i => l (b i), fun i => -r (b i), by ext; simp [op_one, (k _).1]⟩
  have q : rZ ρ h' (c' + inertiaCoboundary₃ J' ρ y') = rZ ρ h (c + inertiaCoboundary₃ J ρ y) := by
    simp only [map_add, map_sub, rZ_coboundary_eq] at hb ⊢; linear_combination -hb
  have m := add_mem hc (inertiaCoboundary_mem_inertiaCocycles y)
  replace q (g) := ((op_eq_iff (fits_one h')).1 (congrFun q g)).trans (co_op (fits_one h) _)
  obtain ⟨z, cz, hz⟩ := Lives.sup ⟨_, m.1, fun _ => rfl⟩ ⟨_, (add_mem hc' (inertiaCoboundary_mem_inertiaCocycles y')).1, q⟩
  have l : rZ ρ le_sup_left z = c + inertiaCoboundary₃ J ρ y := funext fun g => (op_eq_iff (fits_one le_sup_left)).2 (hz g)
  exact ⟨z, ⟨cz, fun v w => op_inj ρ le_sup_left (by rw [← l] at m; simpa [rZ_apply_eq_op_one, inertiaTwist_eq_op] using m.2 v w)⟩, y, y', l,
    funext fun g => (op_eq_iff (fits_one le_sup_right)).2 ((hz g).trans (q g).symm)⟩

theorem exists_pieces (h : Cut ρ s) (hΦ : IsFrob Φ) (c : ∀ j : ℤ, InertiaCocycles (ann s j) ρ) :
    ∃ z ∈ Z1 ρ, ∀ j ∈ Set.Ico 0 (deg Φ.1), inertiaRestrict₂ _ z - (c j).1 ∈ LinearMap.range (inertiaCoboundary₃ _ ρ) := by
  have keep {J : Ivl} {j z} {le : ann s j ≤ J} (y) (k : rZ ρ le z - (c j).1 ∈ LinearMap.range (inertiaCoboundary₃ _ ρ)) :
      rZ ρ le (z + inertiaCoboundary₃ J ρ y) - (c j).1 ∈ LinearMap.range (inertiaCoboundary₃ _ ρ) := by
    rw [map_add, add_sub_right_comm, rZ_coboundary_eq]; exact add_mem k ⟨_, rfl⟩
  have (k : ℤ) (hk : 0 ≤ k) : ∃ J : Ivl, J.fst = s - 1 / 2 ∧ J.snd = s + k - 1 / 2 ∧ ∃ z ∈ InertiaCocycles J ρ,
      ∀ j ∈ Set.Ico 0 k, ∃ le : ann s j ≤ J, rZ ρ le z - (c j).1 ∈ LinearMap.range (inertiaCoboundary₃ _ ρ) := by
    induction k, hk using Int.le_induction with
    | base => exact ⟨.pure _, rfl, by simp, 0, zero_mem _, by simp⟩
    | succ k hk ih =>
      obtain ⟨J, a, b, z, hz, ih⟩ := ih
      have := J.2
      obtain ⟨u, hu, y, y', l, r⟩ := exists_sup (h (k - 1)) (le_of (by ivl)) (le_of (by ivl)) (by simp; linarith) (by simp [about]; linarith) hz (c k).2
      refine ⟨_, Eq.trans ?_ a, Eq.trans (b := s + k + 1 / 2) ?_ (by push_cast; ring), u, hu, fun j hj => ?_⟩
      iterate 2 simp [about]; linarith
      obtain rfl | lt := (Int.lt_add_one_iff.1 hj.2).eq_or_lt
      · exact ⟨le_sup_right, y', by rw [r, add_sub_cancel_left]⟩
      obtain ⟨le, q⟩ := ih j ⟨hj.1, lt⟩
      refine ⟨le.trans le_sup_left, ?_⟩
      convert keep y q using 2
      rw [← l]; funext g; simp [rZ_apply_eq_op_one]
  obtain ⟨J, a, b, z, hz, k⟩ := this _ hΦ.1.le
  have := J.2
  have F : Fund Φ (halfIntegerCircle s (-1)) J := ⟨hΦ, by simp; linarith, by simp; linarith⟩
  obtain ⟨y₀, h₀⟩ := (h _).2 (rZ_mem_cocycles F.le hz)
  obtain ⟨y₁, h₁⟩ := (h (deg Φ.1 - 1)).2 (rZ_mem_cocycles (le_of (by ivl)) hz)
  have f : Fits Φ (halfIntegerCircle s (deg Φ.1 - 1)) (halfIntegerCircle s (-1)) := by ivl
  obtain ⟨u, hu, y, l, -⟩ := F.exists_cocycle (b := op ρ Φ _ _ f y₁ - y₀) ⟨hz, fun g g' e => by
    rw [map_sub, h₀, Pi.sub_apply, rZ_apply_eq_op_one, op_one, sub_left_inj, show twA ρ Φ F.mem = op ρ Φ _ _ F.fits from rfl]
    simpa only [rZ_apply_eq_op_one, inertiaCoboundary_apply, inertiaTwist_eq_op, map_sub, op_op, mul_one, show ofI g * Φ = Φ * ofI g' from Subtype.ext e]
      using congrArg (op ρ Φ _ _ f) (congrFun h₁ g')⟩
  refine ⟨u, hu, fun j hj => ?_⟩
  convert keep y (k j hj).2 using 2
  rw [← l]; funext g; simp [rZ_apply_eq_op_one, inertiaRestrict_eq]

variable [HasQuad K]
theorem bodd_deg (j : ℤ) (w : weil K) : (j + deg w.1).bodd = j.bodd := (even_deg w).elim fun _ h => by simp [h]

end ArtinSoluble.L.Blk.BlockSummands
