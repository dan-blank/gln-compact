import GaussianModel.Foundations.Nullstellensatz.Gates.Groups
import GaussianModel.Foundations.Existence.TracialUltrapower.Character
import GaussianModel.Foundations.Existence.TracialUltrapower.Ultrapower

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Gates
open Equiv Set Filter Topology Existence Existence.Model
open scoped ComplexOrder

section
variable {G B N : Type} [Group G] [TracialVonNeumannAlgebra B] [TracialVonNeumannAlgebra N] {H H' : Subgroup G} {φ ψ : G → ℂ} {u : G → B} {v : G → N} {a b : G}

theorem exists_conv_pair {A : Type} [CStarAlgebra A] (π : A →⋆ₐ[ℂ] B) (f : A →⋆ₐ[ℂ] N) (t : ∀ a, τ (f a) = τ (π a)) {x : B} (s : IsSelfAdjoint x)
    (d : Spans (range π) x) : ∃ (b : ℕ → A) (y : N), Conv atTop (fun n => π (b n)) x ∧ Conv atTop (fun n => f (b n)) y := by
  have near (n : ℕ) : ∃ b, ‖b‖ ≤ ‖x‖ ∧ ‖π b - x‖₂ ≤ 3 * (1 / (n + 1)) := by
    obtain ⟨_, m, l⟩ := spans_iff.1 d (1 / (n + 1)) (by positivity)
    obtain ⟨a, rfl⟩ := (Submodule.span_le (p := LinearMap.range π.toLinearMap)).2 le_rfl m
    exact (exists_bounded_near π s a).imp fun b p => ⟨p.1, by grw [nrm_sub_rev, p.2, ← l.le]; rfl⟩
  choose b bd near using near
  have c : Conv atTop (fun n => π (b n)) x :=
    conv_iff.2 (squeeze_zero (by simp) near (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3 : ℝ)))
  have e (a a') : dist (toL2 (f a)) (toL2 (f a')) = dist (toL2 (π a)) (toL2 (π a')) := by simp only [dist_toL2, tracialL2Norm, tr_def, ← map_sub, ← map_star, ← map_mul, t]
  obtain ⟨y, c'⟩ := exists_conv (fun n => (NonUnitalStarAlgHom.norm_apply_le f _).trans (bd n)) (by simpa only [Metric.cauchySeq_iff, e] using Tendsto.cauchySeq c)
  exact ⟨b, y, c, c'⟩

structure IsRep (H : Subgroup G) (φ : G → ℂ) (u : G → B) : Prop where
  one : u 1 = 1
  mul {a b : G} : a ∈ H → b ∈ H → u a * u b = u (a * b)
  star_eq {a : G} : a ∈ H → star (u a) = u a⁻¹
  τ_eq {a : G} : a ∈ H → τ (u a) = φ a

namespace IsRep
variable (h : IsRep H φ u)
include h

theorem mono (l : H' ≤ H) (e : ∀ a ∈ H', φ a = ψ a) : IsRep H' ψ u :=
  ⟨h.one, fun a b => h.mul (l a) (l b), fun a => h.star_eq (l a), fun a => (h.τ_eq (l a)).trans (e _ a)⟩

theorem mem_unitary (m : a ∈ H) : u a ∈ unitary B := by simp [Unitary.mem_iff, h.star_eq, h.mul, h.one, m]

theorem isUnit (m : a ∈ H) : IsUnit (u a) := (Unitary.toUnits ⟨_, h.mem_unitary m⟩).isUnit

theorem eq (m : a ∈ H) (n : b ∈ H) (o : φ 1 = 1) (e : φ (a⁻¹ * b) = 1) : u a = u b := by
  have p : τ (star (u a) * u b) = 1 := by rw [h.star_eq m, h.mul (inv_mem m) n, h.τ_eq (mul_mem (inv_mem m) n), e]
  have q : τ (star (u b) * u a) = 1 := by simpa [p] using τ_star (star (u a) * u b)
  by_contra z
  simpa [mul_sub, sub_mul, p, q, (h.mem_unitary m).1, (h.mem_unitary n).1, h.one ▸ h.τ_eq H.one_mem, o] using τ_pos (sub_ne_zero.2 z)

theorem exists_hom (k : IsRep H φ v) (d : ∀ x, Spans (u '' H) x) : ∃ f : B →⋆ₐ[ℂ] N, (∀ x, τ (f x) = τ x) ∧ ∀ a ∈ H, f (u a) = v a := by
  let i : B × N →L[ℂ] L2 B × L2 N := toL2.prodMap toL2
  let V := (Submodule.span ℂ ((fun a => i (u a, v a)) '' H)).topologicalClosure
  have cl : IsClosed (V : Set (L2 B × L2 N)) := Submodule.isClosed_topologicalClosure _
  have gen {a} (m : a ∈ H) : i (u a, v a) ∈ V := subset_closure (Submodule.subset_span ⟨a, m, rfl⟩)
  have ind {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (F : L2 B × L2 N →L[ℂ] E) {W : Submodule ℂ E} (c : IsClosed (W : Set E))
      (g : ∀ a ∈ H, F (i (u a, v a)) ∈ W) {x} (m : x ∈ V) : F x ∈ W :=
    Submodule.topologicalClosure_minimal _ (t := W.comap F.toLinearMap) (Submodule.span_le.2 (forall_mem_image.2 g)) (c.preimage F.continuous) m
  clear_value V
  have mul {p q} (x : i p ∈ V) (y : i q ∈ V) : i (p * q) ∈ V := by
    simpa [i, Prod.map] using ind ((rmul q.1).prodMap (rmul q.2)) cl (fun a m => by
      simpa [i, Prod.map] using ind ((lmul (u a)).prodMap (lmul (v a))) cl (fun b n => by simpa [i, h.mul m n, k.mul m n] using gen (mul_mem m n)) y) x
  have one (c : ℂ) : i (algebraMap ℂ _ c) ∈ V := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul]; exact V.smul_mem c (by simpa only [h.one, k.one] using! gen H.one_mem)
  let C : StarSubalgebra ℂ (B × N) :=
    { carrier := {p | i p ∈ V ∧ i (star p) ∈ V}
      mul_mem' := fun x y => ⟨mul x.1 y.1, by rw [star_mul]; exact mul y.2 x.2⟩
      add_mem' := fun x y => ⟨by simpa using add_mem x.1 y.1, by simpa using add_mem x.2 y.2⟩
      algebraMap_mem' := fun c => ⟨one c, by rw [← algebraMap_star_comm]; exact one _⟩
      star_mem' := fun x => ⟨x.2, by simpa using x.1⟩ }
  obtain ⟨A, _, j, inj, r⟩ := exists_subalgebra C ((cl.preimage i.continuous).inter (cl.preimage (i.continuous.comp continuous_star)))
  have mem (a) := (r _).2 ⟨a, rfl⟩
  replace gen {a} (m : a ∈ H) := (r (u a, v a)).1 ⟨gen m, by simpa only [Prod.star_def, h.star_eq m, k.star_eq m] using gen (inv_mem m)⟩
  let π := (StarAlgHom.fst ℂ B N).comp j; let f := (StarAlgHom.snd ℂ B N).comp j
  have t (a) : τ (f a) = τ (π a) := by
    symm; simpa [i, f, π, inner_toL2, add_neg_eq_zero] using ind (E := ℂ) (W := ⊥) ((innerSL ℂ (toL2 (1 : B))).coprod (-innerSL ℂ (toL2 (1 : N)))) (by simp)
      (fun a m => by simp [i, inner_toL2, h.τ_eq m, k.τ_eq m]) (mem a).1
  have sa {x : B} (s : IsSelfAdjoint x) : x ∈ π.range := by
    obtain ⟨b, y, c, c'⟩ := exists_conv_pair π f t s ((d x).mono (image_subset_iff.2 fun a m => (gen m).imp fun _ => congrArg Prod.fst))
    exact ((r (x, y)).1 ⟨cl.mem_of_tendsto (Tendsto.prodMk_nhds c c') (.of_forall fun n => (mem _).1),
      cl.mem_of_tendsto (Tendsto.prodMk_nhds c.star c'.star) (.of_forall fun n => (mem _).2)⟩).imp fun _ => congrArg Prod.fst
  have s (x) : x ∈ π.range := realPart_add_I_smul_imaginaryPart x ▸ add_mem (sa (realPart x).2) (SMulMemClass.smul_mem _ (sa (imaginaryPart x).2))
  obtain ⟨F, e⟩ := exists_factor π s f t
  refine ⟨F, (Function.Surjective.forall (f := π) s).2 fun a => by rw [e, t], fun a m => let ⟨b, q⟩ := gen m; by simpa [π, f, q] using e b⟩

end IsRep
end

variable {R N : Type} [Field R] {S T : Set Site}

variable (R) in
abbrev Big := Aut R × Aut ℝ × ℤˣ

variable (R) in
def both : Perm Pt →* Big R := (permuteHom R).prod ((permuteHom ℝ).prod 1)

def sited (S : Set Site) : Subgroup (Big R) where
  carrier := {a | Within S a.1 ∧ Within S a.2.1}
  one_mem' := by simp
  mul_mem' h k := ⟨h.1.mul k.1, h.2.mul k.2⟩
  inv_mem' h := ⟨h.1.inv, h.2.inv⟩

abbrev moved (g : Perm Site) (a : Big R) : Big R := both R (along g) * a * (both R (along g))⁻¹

variable {a b : Big R} {P : Subgroup (Big R)} {φ : Big R → ℂ} {g : Perm Site}

theorem sited_mono (l : S ⊆ T) : sited (R := R) S ≤ sited T := fun _ h => ⟨h.1.mono l, h.2.mono l⟩

theorem moved_mem (h : a ∈ sited S) (g : Perm Site) : moved g a ∈ sited (g '' S) := ⟨h.1.conj g, h.2.conj g⟩

def small (P : Subgroup (Big R)) : Subgroup (Big R) where
  carrier := {a | a ∈ P ∧ ∃ S : Set Site, S.Countable ∧ a ∈ sited S}
  one_mem' := ⟨one_mem _, ∅, by simp⟩
  mul_mem' := fun ⟨a, _, c, h⟩ ⟨b, _, d, k⟩ => ⟨mul_mem a b, _, c.union d, mul_mem (sited_mono (by simp) h) (sited_mono (by simp) k)⟩
  inv_mem' := by simp

structure IsTrace (P : Subgroup (Big R)) (φ : Big R → ℂ) : Prop where
  mem (g : Perm Site) : both R (along g) ∈ P
  char : IsCharacter fun a : P => φ a
  mul {a b : Big R} {S : Set Site} : a ∈ P → b ∈ P → a ∈ sited S → b ∈ sited Sᶜ → φ (a * b) = φ a * φ b
  zero {a : Big R} : a.1 ≠ 1 → φ a = 0

theorem IsTrace.moved (t : IsTrace P φ) (m : a ∈ small P) (g) : moved g a ∈ small P :=
  let ⟨m, _, c, h⟩ := m; ⟨mul_mem (mul_mem (t.mem g) m) (inv_mem (t.mem g)), _, c.image g, moved_mem h g⟩

structure IsModel [Moves N] (P : Subgroup (Big R)) (φ : Big R → ℂ) (u : Big R → N) : Prop extends IsRep (small P) φ u where
  trace : IsTrace P φ
  spans (x) : Spans (u '' small P) x
  move_eq (g : Perm Site) {a : Big R} : a ∈ small P → move g (u a) = u (moved g a)

end GaussianFoundations.Nullstellensatz.Gates
