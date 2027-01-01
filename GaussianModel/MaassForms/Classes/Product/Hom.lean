import GaussianModel.MaassForms.Classes.Product.Heights

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {Ω Ω' Ω'' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] [Tensor Ω''] [Complete Ω''] {ι ι' ι'' κ κ' μ : Type} [Finite μ]
  {A : Ω.Sub μ} {X Y : Sys Ω}

namespace Product
variable {V : Product Ω ι} {V' : Product Ω' ι'} {V'' : Product Ω'' ι''} {e : ι ↪ ι'} {e' : ι' ↪ ι''} {c : ι → ℝ} {c' : ι' → ℝ} {R : Set ι}

theorem IsSubproduct.fieldOn_eq {W : Product Ω ι'} (h : V.IsSubproduct W e) (l : W.const ≤ V.const) (i) : V.fieldOn {i} = V.const ⊔ W.fieldOn {e i} := by
  rw [V.fieldOn_singleton, (W.generic_const (h.axis i)).adjoin_eq l V.rich, W.adjoin_const (h.axis i)]

theorem IsSubproduct.fieldOn_le_of_le {W : Product Ω ι'} (h : V.IsSubproduct W e) (l : V.const ≤ W.const) (R) : V.fieldOn R ≤ W.fieldOn (e '' R) :=
  (h.fieldOn_le R).trans (sup_le (l.trans (W.const_le_fieldOn _)) le_rfl)

namespace Hom
variable (f : V.Hom V' e c)

theorem fieldOn (a : V.fieldOn R A) : V'.fieldOn (e '' R) (f.emb A) :=
  ((V.fieldOn_le_iff (F := f.emb.preimage _)).2 ⟨fun _ _ _ a => ⟨V.const_le a, V'.const_le_fieldOn _ (f.const a)⟩,
    fun i m _ _ _ a => ⟨V.fieldOn_le _ a, V'.fieldOn_mono (by simpa) (f.mem a)⟩⟩ a).2
theorem field (a : V.field A) : V'.field (f.emb A) := V'.fieldOn_le _ (f.fieldOn a)

theorem sys_sys {N A : Ω.Sub Unit} (n : V.field N) (a : V.field A) : f.sys (Maass.sys N A) = Maass.sys (f.emb N) (f.emb A) := Sys.map_sys _ n a

@[simp] theorem sys_one : f.sys 1 = 1 := by rw [Sys.one_def, f.sys_sys (Class.top _) (Class.bot _)]; simp [Sys.one_def]
@[simps] def copy (d : ι ↪ ι') (s : ι → ℝ) (hd : ∀ i, e i = d i) (hs : ∀ i, c i = s i) : V.Hom V' d s :=
  ⟨f.emb, fun i => hs i ▸ f.pos i, f.const, fun {_ _ _ i} a => hd i ▸ f.mem a, fun i w a => by rw [← hd, ← hs]; exact f.h0 i w a⟩

def comp (g : V'.Hom V'' e' c') (f : V.Hom V' e c) : V.Hom V'' (e.trans e') fun i => c' (e i) * c i where
  emb := g.emb.comp f.emb fun _ _ _ => f.field
  pos i := mul_pos (g.pos _) (f.pos i)
  const a := g.const (f.const a)
  mem a := g.mem (f.mem a)
  h0 i w a := by rw [mul_assoc, mul_assoc, ← f.h0 i w a]; exact g.h0 _ _ (f.field a)

@[simp] theorem comp_emb (g : V'.Hom V'' e' c') : (g.comp f).emb A = g.emb (f.emb A) := rfl

def part {U : Product Ω κ} {U' : Product Ω' κ'} {t : κ ↪ ι} {t' : κ' ↪ ι'} (h : U.IsSubproduct V t) (h' : U'.IsSubproduct V' t') (d : κ ↪ κ') (hd : ∀ a, t' (d a) = e (t a))
    (l : V.const ≤ U.const) (l' : V'.const ≤ U'.const) (m : ∀ ⦃μ : Type⦄ [Finite μ] ⦃A : Ω.Sub μ⦄, U.const A → U'.const (f.emb A)) :
    U.Hom U' d fun a => c (t a) :=
  ⟨f.emb.restrict h.field_le, fun _ => f.pos _, fun a => m a, fun {_ _ _ i} a => by
    refine (show U.fieldOn {i} ≤ f.emb.preimage (U'.fieldOn {d i}) from ?_) a |>.2
    rw [h.fieldOn_eq l, h'.fieldOn_eq l', hd]
    exact sup_le (fun _ _ _ a => ⟨h.field_le (U.const_le a), SubField.sup_left (m a)⟩) fun _ _ _ a => ⟨V.fieldOn_le _ a, SubField.sup_right (f.mem a)⟩,
  fun {_ _ A} i w a => by
    have : U.field ≤ f.emb.preimage U'.field := U.fieldOn_le_iff.2 <| (fun c => ⟨c, fun i _ => h.fieldOn_eq l i ▸ sup_le c fun _ _ _ a =>
      ⟨V.fieldOn_le _ a, U'.fieldOn_le _ ((h'.fieldOn_eq l' (d i)).ge (SubField.sup_right (hd i ▸ f.mem a)))⟩⟩)
        (show U.const ≤ f.emb.preimage U'.field from fun _ _ _ a => ⟨h.field_le (U.const_le a), U'.const_le (m a)⟩)
    rw [PartialFieldEmb.restrict_apply, ← h'.h0_eq _ (this a).2, ← h.h0_eq _ a, hd]; exact f.h0 _ w (h.field_le a)⟩

@[simp] theorem part_emb {U : Product Ω κ} {U' : Product Ω' κ'} {t t'} (h : U.IsSubproduct V t) (h' : U'.IsSubproduct V' t') (d hd l l' m) :
    (f.part h h' d hd l l' m).emb A = f.emb A := rfl

@[simp] theorem part_sys {U : Product Ω κ} {U' : Product Ω' κ'} {t t'} (h : U.IsSubproduct V t) (h' : U'.IsSubproduct V' t') (d hd l l' m) :
    (f.part h h' d hd l l' m).sys X = f.sys X := rfl

end Hom

def IsSubproduct.hom {W : Product Ω ι'} (h : V.IsSubproduct W e) (l : V.const ≤ W.const) : V.Hom W e 1 :=
  ⟨.refl _, fun _ => one_pos, fun a => l a, fun a => by simpa using h.fieldOn_le_of_le l _ a, fun i w a => by simp [h.h0_eq i a]⟩

@[simp] theorem IsSubproduct.hom_emb {W : Product Ω ι'} (h : V.IsSubproduct W e) (l) : (h.hom l).emb A = A := rfl

@[simp] theorem IsSubproduct.hom_sys {W : Product Ω ι'} (h : V.IsSubproduct W e) (l) : (h.hom l).sys X = X := X.sys_source

abbrev Hom.id (V : Product Ω ι) : V.Hom V (.refl ι) 1 := (IsSubproduct.of_const (W := V) (e := .refl ι) (fun _ => rfl) le_rfl).hom le_rfl

end Product

end Maass
