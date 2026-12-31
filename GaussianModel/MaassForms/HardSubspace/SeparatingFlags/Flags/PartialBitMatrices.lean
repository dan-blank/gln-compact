import GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Flags.Exchanges
import GaussianModel.MaassForms.HardSubspace.Scales.SeparatingSubspace

noncomputable section
namespace Maass.HardSubspace₂.SeparatingFlags₂.Flags
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Scales Function MeasureTheory Set
variable {L : Lin} {ι κ β ρ A B P : Type} [Finite ι] [Finite κ] [Finite β] [Finite ρ] [Finite A] [Finite B] [Finite P] {w : ℝ}

variable (L) in
def Injects (g : Mat ι ι) : Prop := Injective (g.app (M := L.M))

variable (L) in
def Undoes (f g : Mat ι ι) : Prop := ∃ d ≠ (0 : ℤ), ∀ x : ι → L.M, f.app (g.app x) = d • x

section
variable {f g : Mat ι ι}

omit [Finite ι] in
theorem Undoes.injects [IsAddTorsionFree L.M] (h : Undoes L f g) : Injects L g := fun x y e =>
  let ⟨_, n, h⟩ := h; zsmul_right_injective n (by simp only [← h, e])

omit [Finite ι] in
theorem Undoes.left (h : Undoes L f g) (ρ) : Undoes L (f.left ρ) (g.left ρ) := h.imp fun _ h => ⟨h.1, fun x => by ext; simp [h.2]⟩

omit [Finite ι] in
theorem Injects.left (h : Injects L g) (ρ) : Injects L (g.left ρ) := fun x y e => funext fun p =>
  congrFun (@h (fun i => x (i, p.2)) (fun i => y (i, p.2)) (funext fun i => by simpa using congrFun e (i, p.2))) p.1

variable [Ranked L]

theorem Injects.rk_eq (h : Injects L g) (X : L.Sub ι) : rk (X.map g) = rk X := rk_map_eq fun _ _ e => h (by simpa)

def Injects.map (h : Injects L g) : GaussianFoundations.Flag.Map (L.Sub ι) (L.Sub ι) :=
  .ofRk (Lin.Sub.map g) (fun _ _ => Lin.Sub.map_mono g) (eq_of_le_of_rk_le le_top (h.rk_eq _).ge) h.rk_eq

theorem Injects.isEmb (h : Injects L g) : h.map.IsEmb := ⟨⟨h.rk_eq⟩, fun _ _ => SetLike.coe_injective (image_inter h)⟩

theorem Undoes.close [IsAddTorsionFree L.M] (h : Undoes L f g) {y : SubspaceFlag₂ L ι} (a : ∀ t, (y t).map g ≤ y (t - w)) (b : ∀ t, (y t).map f ≤ y (t - w)) :
    Close (y.map h.injects.map) y w := fun t => ⟨a t, fun x m => by
  have i := h.injects
  obtain ⟨d, n, h⟩ := h
  obtain ⟨u, -, rfl⟩ := mem_map.1 (i.map.top.ge (mem_top (x := x)))
  have k : (y (t - w)).map (f.comp g) = y (t - w) := eq_of_le_of_rk_le (Lin.Sub.map_le_iff.2 fun x m => by simpa [h] using zsmul_mem m d)
    (rk_map_eq fun x _ => by simp [h, n]).ge
  obtain ⟨v, m, e⟩ := mem_map.1 (k.ge (b t (mem_map.2 ⟨_, m, rfl⟩)))
  exact mem_map.2 ⟨v, m, congrArg _ (zsmul_right_injective n (by simpa only [Mat.comp_app, h] using e))⟩⟩

end

section
variable [Ranked L]

def moves (Y : SubspaceFlag₂ L (β × ρ)) {g : Mat (κ × β) (κ × β)} (h : Injects L g) : ℝ := measureRootMeanSquare (gap (Y.map (copies κ)) ((Y.map (copies κ)).map (h.left ρ).map))

def front (s : A ↪ P) (y : SubspaceFlag₂ L (P → Bool)) : SubspaceFlag₂ L ((A → Bool) × (P → Bool)) := (y.map (push (out s))).map (rename (Equiv.sumArrowEquivProdArrow ..))

theorem map_copies_front_eq (s : A ↪ P) (y : SubspaceFlag₂ L (P → Bool)) :
    (front s y).map (copies (B → Bool)) = (y.map (push ((out s).trans (.sumMap .inr (.refl P))))).map (rename triple) :=
  GaussianFoundations.Flag.ext fun _ => (copies_rename _).trans (congrArg _ (push_push ..))

theorem moves_swap (s : A ↪ P) (y : SubspaceFlag₂ L (P → Bool)) (h : Injects L (.pull Prod.swap)) : moves (front s y) h = exchangeDisplacement y (range s) := by
  have (z : SubspaceFlag₂ L _) : (z.map (rename triple)).map (h.left _).map = (z.map (push ((Equiv.sumComm A A).sumCongr (.refl P)).toEmbedding)).map (rename triple) :=
    GaussianFoundations.Flag.ext fun _ => swap_rename _
  rw [moves, map_copies_front_eq, this, gap_rename, map_push, Apart.gap_eq]
  intro p q; clear this
  obtain ⟨p, rfl⟩ | u := em (p ∈ range s) <;> obtain ⟨q, rfl⟩ | v := em (q ∈ range s) <;> simp [out_off, *, -mem_range]
  all_goals grind

end

variable [Tensor L] [Nonempty ρ] {Φ : L.Sub (ρ ⊕ Unit)}

def packed (p : IsPacking Φ) : GaussianFoundations.Flag.Map (L.Sub (ι × ρ)) (L.Sub ι) :=
  ⟨pack (packAlong ι Φ), fun _ _ => pack_mono, (p.along ι).pack_bot, (p.along ι).pack_top, 1, fun X Y l => by
    rw [← (p.along ι).rk_unpack, ← (p.along ι).rk_unpack (Y := pack _ X), (p.along ι).unpack_pack, (p.along ι).unpack_pack]
    simpa using GaussianFoundations.Flag.rectangle l (le_top (a := (packBase Φ).pow _))⟩

theorem gap_packed (p : IsPacking Φ) {T} (f : On Tᶜ Φ) {y z : SubspaceFlag₂ L (ι × ρ)} (a : ∀ t, On T (y t)) (b : ∀ t, On T (z t)) :
    gap (y.map (packed p)) (z.map (packed p)) = gap y z := by
  rw [gap, GaussianFoundations.Flag.joint_eq (J := (Nat.card ρ : NNReal)⁻¹ • y.joint z)]
  · rw [Measure.map_smul, gap, smul_smul]; simp [mul_comm]; try fun_prop
  intro s t; change _ = rk (pack _ _ ⊓ pack _ _)
  rw [← (p.along ι).pack_inf, (p.along ι).rk_pack (On.indep_compl (Class.inf _ (a s) (b t)) f).base, p.rk_base,
    ← GaussianFoundations.Flag.joint_quadrant]; simp [mul_comm]

theorem exists_pack [Complete L] {k : SubField L} (p : k.HasPackings) {Y : SubspaceFlag₂ L (β × ρ)} (m : ∀ t, k (Y t)) {S} (s : Y.LawSupportedIn S) :
    ∃ y : SubspaceFlag₂ L β, (∀ t, k (y t)) ∧ y.LawSupportedIn S ∧ ∀ {κ : Type} [Finite κ] {g} (h : Injects L g),
      measureRootMeanSquare (gap (y.map (repeats κ)) ((y.map (repeats κ)).map h.map)) = moves Y h := by
  obtain ⟨T, c, o⟩ := exists_on_of_separable Y.antitone.stronglyMeasurable.isSeparable_range
  obtain ⟨Φ, p, n, f⟩ : ∃ Φ : L.Sub (ρ ⊕ Unit), IsPacking Φ ∧ k Φ ∧ On Tᶜ Φ :=
    have ⟨Φ, p, m⟩ := p ρ
    have ⟨g, _, o⟩ := exists_perm_off (ι := Unit) c (Class.top _) Φ
    ⟨perm g Φ, p.hom (perm g : Emb L L).toHom, k.perm_mem g m, o⟩
  refine ⟨Y.map (packed p), fun t => k.toClass.pack (k.toClass.packAlong n) (m t), s.map _, fun {κ} _ g h => ?_⟩
  have t t : On T (copies κ (Y t)) := Class.reindex _ (Class.left _ (o _ ⟨t, rfl⟩))
  have e : (Y.map (copies κ)).map (packed p) = (Y.map (packed p)).map (repeats κ) := GaussianFoundations.Flag.ext fun t => (p.along _).pack_eq fun v w m =>
    mem_copies.trans (.trans (forall_congr' fun k => ((p.along β).mem_pack_iff (mem_packAlong.2 fun b => mem_packAlong.1 m (k, b))).symm) mem_right.symm)
  rw [moves, ← gap_packed p f (y := Y.map (copies κ)) (z := .map _ (h.left ρ).map) t fun s => Class.map _ (t s), ← e]
  congr 2; ext1 s; exact (p.pack_map g (On.indep_compl (t s) f)).symm

end Maass.HardSubspace₂.SeparatingFlags₂.Flags
