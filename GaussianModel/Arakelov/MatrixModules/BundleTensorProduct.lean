import GaussianModel.Arakelov.MatrixModules.MatrixRank
import GaussianModel.Arakelov.MatrixModules.KoszulExactness
import GaussianModel.Arakelov.MatrixModules.LocalSummands

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov
open Filter Function Legs
open Maass (Scale)
open GaussianFoundations (Site)
open QuaternionForms (Gauge)
open Fintype (card)
open scoped ENNReal

namespace Graded
variable {G G' A A' K σ : Type} [AddCommGroup G] [AddCommGroup G'] [Ring A] [Ring A'] [Ring K] [LinearOrder σ] {𝒜 : Graded G A} {𝒜' : Graded G' A'}
  {S T U : 𝒜.Mod K} (μ : Gauge K) {φ : S.Hom T} {ψ : T.Hom U}

namespace Rep
variable (ρ : 𝒜.Rep 𝒜') {a : G'}

@[simp] theorem coe_map (m) : Subtype.val (ρ.map φ a m) = φ _ ∘ m.1 := rfl

variable (T) in
def proj (a : G') : (ρ.κ a → T (ρ.deg a)) →ₗ[K] ρ.obj T a := .codRestrict _ _ (ρ.mat_mem T (one_mem a))
theorem proj_val (m : ρ.obj T a) : ρ.proj T a m.1 = m := Subtype.ext m.2
theorem map_proj (m) : ρ.map φ a (ρ.proj S a m) = ρ.proj T a (φ _ ∘ m) := Subtype.ext (φ.map_mat m)

theorem mem_range {m : ρ.obj T a} : m ∈ (ρ.map φ a).range ↔ ∀ k, m.1 k ∈ (φ _).range :=
  ⟨fun ⟨s, e⟩ k => ⟨s.1 k, e ▸ rfl⟩, fun h => ⟨ρ.proj S a (h · |>.choose), by rw [map_proj]; exact (congrArg _ (funext (h · |>.choose_spec))).trans (ρ.proj_val m)⟩⟩

theorem injective (h : Injective (φ (ρ.deg a))) : Injective (ρ.map φ a) := fun _ _ e => Subtype.ext (h.comp_left (congrArg Subtype.val e))
theorem surjective (h : Surjective (φ (ρ.deg a))) : Surjective (ρ.map φ a) := fun _ => ρ.mem_range.2 fun _ => h _
theorem exact (h : Exact (φ (ρ.deg a)) (ψ _)) : Exact (ρ.map φ a) (ρ.map ψ a) := fun _ =>
  Subtype.ext_iff.trans (funext_iff.trans ((forall_congr' fun _ => h _).trans ρ.mem_range.symm))
end Rep
end Graded

variable {τ : Scale} {A G K Λ σ : Type} [CommRing A] [AddCommGroup G] [Ring K] [Fintype Λ] {U V W : τ → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (V i)]
  [∀ i, Fintype (W i)] [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (W i)] {C : Forms τ A G} {a b c a' b' : G} {r n : ℕ}
  {f f' : ∀ i, Matrix (V i) (W i) A} {g : ∀ i, Matrix (U i) (V i) A}

variable (C) in
@[simps] def Forms.shift (e : Site ↪ Site) : C.graded.Map C.graded := ⟨Legs.shift e, .id G, (shift_mem · e)⟩

namespace Layout
variable (L : Layout Λ) (P : Place Λ V) (Q : Place Λ W)

theorem commute (x : Legs τ A) (k n) : Commute (shift L.spare x) (P.mat L.legs Q f k n) := x.ind fun x => mk_congr fun i =>
  show Commute (Rows.shift L.spare (x i)) (Place.stage ..) by
    rw [Place.stage_apply]
    refine .sum_right _ _ _ fun _ _ => .sum_right _ _ _ fun _ _ => ?_
    split_ifs; exacts [(Rows.commute_shift L.ne ..).symm.mul_right (Rows.commute_scalar ..).symm, .zero_right _]

theorem mul_smul {ι : Type} (x : Legs τ A) (m : Matrix Q.κ ι (Legs τ A)) : P.mat L.legs Q f * shift L.spare x • m = shift L.spare x • (P.mat L.legs Q f * m) := by
  ext; simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, (L.commute P Q ..).left_comm]

variable (C) in
abbrev times : C.graded.Rep C.graded where
  κ _ := P.κ
  deg a := a
  mat _ _ := .mk' (shift L.spare · • P.mat L.legs P fun _ => 1) (by simp [add_smul])
  maps h _ _ := C.graded.mul_mem (shift_mem h _) (P.mat_mem P (.one C.one) ..)
  mul _ _ := by simp [L.mul_smul, Place.mat_mul, smul_smul]

end Layout

namespace Graded.Mod
variable (T : C.graded.Mod K) {S : C.graded.Mod K} (μ : Gauge K) (L : Layout Λ) (O : Place Λ U) (P : Place Λ V) (Q : Place Λ W) {x : Legs τ A}

def times : C.graded.Mod K := (L.times C P).obj T

open scoped Classical in
def arrow (a b : G) (f : ∀ i, Matrix (V i) (W i) A) : T.times L P a →ₗ[K] T.times L Q b :=
  if h : Entries (C.deg (b - a)) f then (T.mat a b (P.mat L.legs Q f)).restrict fun m _ =>
    (T.mat_mat (P.maps Q h) ((L.times C Q).maps (Rep.one_mem b)) m).trans (by simp [Place.mat_mul]) else 0

variable {T L O P Q}

theorem coe_arrow (h : Entries (C.deg (b - a)) f) (m) : (T.arrow L P Q a b f m).1 = T.mat a b (P.mat L.legs Q f) m.1 := by rw [arrow, dite_eq_left h]; rfl

theorem arrow_congr (h : Entries (C.deg (b - a)) f) (e : ∀ᶠ i in τ.𝒰, f i = f' i) (m) : T.arrow L P Q a b f m = T.arrow L P Q a b f' m :=
  Subtype.ext (by rw [coe_arrow h, coe_arrow (h.congr e), P.mat_congr Q e])

@[simp] theorem arrow_zero (m) : T.arrow L P Q a b (fun _ => 0) m = 0 := Subtype.ext ((coe_arrow .zero m).trans (by simp))

theorem arrow_add (h : Entries (C.deg (b - a)) f) (k : Entries (C.deg (b - a)) f') (m) : T.arrow L P Q a b (fun i => f i + f' i) m = T.arrow L P Q a b f m + T.arrow L P Q a b f' m :=
  Subtype.ext (by rw [coe_arrow (h.add k), P.mat_add, T.mat_add (P.maps Q h) (P.maps Q k), ← coe_arrow h, ← coe_arrow k]; rfl)

theorem arrow_arrow (h : Entries (C.deg (b - a)) g) (k : Entries (C.deg (c - b)) f) (m) :
    T.arrow L P Q b c f (T.arrow L O P a b g m) = T.arrow L O Q a c (fun i => g i * f i) m :=
  Subtype.ext (by rw [coe_arrow k, coe_arrow h, coe_arrow (h.comp P k), T.mat_mat (O.maps P h) (P.maps Q k), Place.mat_mul])

theorem arrow_smul {y} (h : C.deg (b - a) y) (m) : T.arrow L P P a b (fun i => y i • 1) m = (T.times L P).act a b (const y) m :=
  Subtype.ext ((coe_arrow (.smul (.one C.one) (C.mul_mem h ·)) m).trans (.trans (by simp [Place.mat_smul]) ((L.times C P).coe_act T (const_mem h) m).symm))

theorem arrow_act (h : Entries (C.deg (b - a)) f) (k : x ∈ C.graded.deg (a' - a)) (e : a' - a = b' - b) (m) :
    T.arrow L P Q a' b' f ((T.times L P).act a a' x m) = (T.times L Q).act b b' x (T.arrow L P Q a b f m) := Subtype.ext <| by
  have h' : Entries (C.deg (b' - a')) f := h.cast (by grind)
  rw [coe_arrow h']; erw [Rep.coe_act _ T k, Rep.coe_act _ T (cast k e)]
  rw [coe_arrow h, T.mat_mat ((L.times C P).maps k) (P.maps Q h'), T.mat_mat (P.maps Q h) ((L.times C Q).maps (cast k e))]
  simp [L.mul_smul, Place.mat_mul]

theorem map_arrow (φ : S.Hom T) (h : Entries (C.deg (b - a)) f) (m) : (L.times C Q).map φ b (S.arrow L P Q a b f m) = T.arrow L P Q a b f ((L.times C P).map φ a m) :=
  Subtype.ext (by rw [Rep.coe_map, coe_arrow h, coe_arrow h, φ.map_mat]; rfl)

@[simp] theorem arrow_one (m) : T.arrow L P P a a (fun _ => 1) m = m := by simpa [← Pi.one_def] using arrow_smul (y := fun _ => 1) (b := a) (by simpa using C.one) m

variable (T L P Q) in
def arrowHom (h : Entries (C.deg (b - a)) f) : ((T.times L P).twist a).Hom ((T.times L Q).twist b) :=
  .of (fun _ => T.arrow L P Q _ _ f) fun _ _ _ k => arrow_act h.cast (cast k) (by simp)

end Graded.Mod

namespace Forms.Axes
open Graded.Mod
variable (x : C.Axes r) (n)

structure IsSplit (a b : G) (f : ∀ i, Matrix (V i) (W i) A) : Prop where
  entries : Entries (C.deg (b - a)) f
  out (j) : ∃ h : ∀ i, Matrix (W i) (V i) A, Entries (C.deg (n • x.unit - (b - a))) h ∧ ∀ᶠ i in τ.𝒰, f i * h i * f i = x.val j i ^ n • f i

structure IsExact (a b c : G) (g : ∀ i, Matrix (U i) (V i) A) (f : ∀ i, Matrix (V i) (W i) A) : Prop where
  left : Entries (C.deg (b - a)) g
  right : Entries (C.deg (c - b)) f
  zero : ∀ᶠ i in τ.𝒰, g i * f i = 0
  out (j) : ∃ (h : ∀ i, Matrix (V i) (U i) A) (k : ∀ i, Matrix (W i) (V i) A), Entries (C.deg (n • x.unit - (b - a))) h ∧ Entries (C.deg (n • x.unit - (c - b))) k ∧
    ∀ᶠ i in τ.𝒰, h i * g i + f i * k i = x.val j i ^ n • 1

variable {x n} (T : C.graded.Mod K) (L : Layout Λ) (O : Place Λ U) (P : Place Λ V) (Q : Place Λ W)

theorem splits (h : Entries (C.deg (b - a)) f) {J} (l : J ≤ (T.arrowHom L P Q h).ker) (k : ∀ j, ∃ (p : _) (k : ∀ i, Matrix (W i) (V i) A), Entries (C.deg (n • x.unit)) p ∧
    Entries (C.deg (n • x.unit - (b - a))) k ∧ (∀ᶠ i in τ.𝒰, p i + f i * k i = x.val j i ^ n • 1) ∧ ∀ e m, T.arrow L P P (a + (-(n • x.unit) + e)) _ p m ∈ J e) :
    Splits x.graded n (T.arrowHom L P Q h).ker J := ⟨l, fun j => by
  obtain ⟨p, k, u, v, e, mem⟩ := k j
  refine ⟨.of (fun _ => T.arrow L P P _ _ p) fun _ _ _ k => arrow_act u.cast (Graded.cast k) (by simp), fun d m => ⟨mem d m, fun z => ?_⟩⟩
  have w := arrow_smul (b := a + d) (y := (x.val j · ^ n)) (by simpa using C.pow_mem (x.mem j) n) m
  rw [← arrow_congr (u.cast.add (h.comp Q v)) e, arrow_add u.cast (h.comp Q v), ← arrow_arrow (P := Q) (b := b + (-(n • x.unit) + d)) h.cast v.cast,
    show T.arrow L P Q _ _ f m = 0 from z, map_zero, add_zero, ← Pi.pow_def, map_pow] at w
  exact w⟩

theorem IsSplit.splits (h : x.IsSplit n a b f) : Splits x.graded n (T.arrowHom L P Q h.1).ker (T.arrowHom L P Q h.1).ker := Axes.splits T L P Q _ le_rfl fun j => by
  obtain ⟨k, v, e⟩ := h.out j
  have u : Entries (C.deg (n • x.unit)) fun i => x.val j i ^ n • 1 - f i * k i := .sub (.smul (.one C.one) (C.mul_mem (C.pow_mem (x.mem j) n) ·)) (h.1.comp Q v)
  exact ⟨_, k, u, v, by simp, fun _ m => (arrow_arrow u.cast h.1.cast m).trans
    ((arrow_congr (u.comp P h.1) (e.mono (by simp +contextual [Matrix.sub_mul])) m).trans (arrow_zero m))⟩

theorem IsExact.splits (h : x.IsExact n a b c g f) : Splits x.graded n (T.arrowHom L P Q h.right).ker (T.arrowHom L O P h.left).range := by
  refine Axes.splits T L P Q _ ?_ fun j => ?_
  · rintro _ _ ⟨m, rfl⟩
    exact (arrow_arrow h.left.cast h.right.cast m).trans ((arrow_congr (h.left.comp P h.right) h.zero m).trans (arrow_zero m))
  obtain ⟨p, k, u, v, e⟩ := h.out j
  exact ⟨_, k, u.comp O h.left, v, e, fun _ m => ⟨_, arrow_arrow u.cast h.left.cast m⟩⟩

end Forms.Axes
end Arakelov
