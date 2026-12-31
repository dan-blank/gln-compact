import GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Flags.ProjectionsAndCentres
import GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.NearlySemistable

noncomputable section
namespace Maass.HardSubspace₂.SeparatingFlags₂.Flags
open GaussianFoundations GaussianFoundations.Flag Lin.Sub Copies
open scoped BigOperators

structure Action (G α : Type) [Group G] [Lattice α] [BoundedOrder α] [RankLattice α] where
  toFun : G → Map α α
  emb (g) : (toFun g).IsEmb
  one (X) : toFun 1 X = X
  mul (g h X) : toFun (g * h) X = toFun g (toFun h X)

variable {G : Type} [Group G]

namespace Action
section
variable {α : Type} [Lattice α] [BoundedOrder α] [RankLattice α]

instance : CoeFun (Action G α) fun _ => G → Map α α := ⟨toFun⟩

variable (A : Action G α) (y z : GaussianFoundations.Flag α)

def Fixes (X : α) : Prop := ∀ g, A g X = X

theorem isLat : IsLat A.Fixes := ⟨by simp [Fixes], by simp [Fixes], fun u v g => by rw [(A.emb g).inf, u, v], fun u v g => by rw [(A.emb g).sup, u, v]⟩

theorem map_mul (g h) : y.map (A (g * h)) = (y.map (A h)).map (A g) := by ext1; exact A.mul ..

@[simp] theorem map_one : y.map (A 1) = y := by ext1; exact A.one _

def comp {H : Type} [Group H] (f : H →* G) : Action H α := ⟨fun h => A (f h), fun _ => A.emb _, by simp [A.one], by simp [A.mul]⟩

def ofInvolution {f : Map α α} (e : f.IsEmb) (h : ∀ X, f (f X) = X) : Action ℤˣ α where
  toFun u := if u = 1 then .id else f
  emb u := by split_ifs; exacts [⟨⟨fun _ => rfl⟩, fun _ _ => rfl⟩, e]
  one := by simp
  mul u v := by obtain rfl | rfl := Int.units_eq_one_or u <;> obtain rfl | rfl := Int.units_eq_one_or v <;> simp [h]

@[simp] theorem fixes_ofInvolution {f : Map α α} {e : f.IsEmb} {h X} : (ofInvolution e h).Fixes X ↔ f X = X :=
  ⟨fun k => by simpa [ofInvolution] using k (-1), fun k u => by simp only [ofInvolution]; split_ifs; exacts [rfl, k]⟩

variable [Fintype G] [CompleteSpace α]

def centre : GaussianFoundations.Flag α := Flags.centre fun g => y.map (A g)

end

variable {L : Lin} [Ranked L] {ι κ : Type} [Finite ι] [Finite κ]

def congr (A : Action G (L.Sub ι)) (e : ι ≃ κ) : Action G (L.Sub κ) :=
  have u (X : L.Sub ι) : (X.reindex e).reindex e.symm = X := by ext; simp
  ⟨fun g => (relabel e).comp ((A g).comp (relabel e.symm)), fun g => ⟨⟨by simp [(A.emb g).rk_eq]⟩, by simp only [Map.comp_apply, (isEmb_relabel _).inf, (A.emb g).inf, implies_true]⟩,
    fun _ => by ext; simp [A.one], by simp [A.mul, u]⟩

end Action

variable {L : Lin} {B α : Type} [Fintype B] [Finite α]

def sign (b i : B → Bool) : ℤ := ∏ j, if b j && i j then -1 else 1

theorem sign_comm (b i : B → Bool) : sign b i = sign i b := by simp only [sign, Bool.and_comm]

theorem sign_add (b i k : B → Bool) : sign b (i + k) = sign b i * sign b k := by
  simp only [sign, ← Finset.prod_mul_distrib]; congr! 1 with j; rw [Pi.add_apply]; cases b j <;> cases i j <;> cases k j <;> rfl

@[simp] theorem sign_zero (b : B → Bool) : sign b 0 = 1 := by simp [sign, Bool.zero_eq_false]

omit [Fintype B] in
@[simp] theorem bits_add_self (i : B → Bool) : i + i = 0 := funext fun _ => BooleanRing.add_self _

@[simp] theorem sign_mul_self (b i : B → Bool) : sign b i * sign b i = 1 := by simp [← sign_add]

def pauliMat (p : (B → Bool) × (B → Bool)) : Mat (B → Bool) (B → Bool) := .of (fun x i => sign p.2 i • x (i + p.1)) (by simp)

@[simp] theorem pauliMat_app {M : Type} [AddCommGroup M] (p) (x : (B → Bool) → M) : (pauliMat p).app x = fun i => sign p.2 i • x (i + p.1) := Mat.of_app ..

@[simp] theorem comap_pauli_zero (X : L.Sub ((B → Bool) × α)) : X.comap (Subquot.mat α (pauliMat 0)) = X := by ext; simp [sign_comm 0]

variable [Ranked L]

variable [DecidableEq B] (two : ∀ x : L.M, x + x = 0 → x = 0)
include two

theorem mem_of_double {X : L.Sub α} {x} (h : x + x ∈ X) : x ∈ X := by
  have i (x : α → L.M) (e : x + x = 0) : x = 0 := funext fun a => two _ (congrFun e a)
  rw [← eq_of_le_of_rk_le (a := X.map (1 + 1)) (b := X) (map_le_iff.2 fun x m => by simpa using add_mem m m) (rk_map_eq fun x _ e => i x (by simpa using e)).ge] at h
  obtain ⟨y, m, e⟩ := mem_map.1 h
  rwa [sub_eq_zero.1 (i (x - y) (by simp at e; rw [sub_add_sub_comm, e, sub_self]))]

variable [Complete L] (y : GaussianFoundations.Flag (L.Sub ((B → Bool) × α)))

end Maass.HardSubspace₂.SeparatingFlags₂.Flags
