import GaussianModel.QuaternionForms.Length.Matrix.Law.Additivity

noncomputable section
namespace QuaternionForms.Mx
open GaussianFoundations.Laurent Function Matrix Filter Topology MulOpposite
open Fintype (card)
open scoped ENNReal

open MatrixLaw

variable {E E' K R ι κ μ ι' κ' : Type} [VField E] [VField E'] [OpField K] [NRing R] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']
  {β α : Type*} [MulAction 𝔖 β] {z : β} {s r t : ℝ}

namespace MatrixLaw
variable {M N : Type} [AddCommGroup M] [Module (𝒪 E)ᵐᵒᵖ M] [AddCommGroup N] [Module (𝒪 E)ᵐᵒᵖ N] {f : M →ₗ[(𝒪 E)ᵐᵒᵖ] N}

theorem share_comap (h : Surjective f) (X Y) : share (.comap f X) (.comap f Y) = share X Y := by
  rw [← share_map_left, Submodule.map_comap_eq_of_surjective h]

theorem share_map (h : Injective f) (X Y) : share (.map f X) (.map f Y) = share X Y := by
  rw [share_map_left, Submodule.comap_map_eq_of_injective h]

theorem share_pi (X Y : ι → Submodule (𝒪 E)ᵐᵒᵖ M) : share (.pi .univ X) (.pi .univ Y) = ∑ i, share (X i) (Y i) := by
  have (n) (X Y : Fin n → Submodule (𝒪 E)ᵐᵒᵖ M) : share (.pi .univ X) (.pi .univ Y) = ∑ i, share (X i) (Y i) := by
    induction n with
    | zero => exact share_eq_zero (Len.eq_zero (Subsingleton.elim ..).le)
    | succ n h =>
      rw [Fin.sum_univ_succ, ← h, ← share_prod, ← share_comap (Fin.consLinearEquiv (𝒪 E)ᵐᵒᵖ fun _ => M).surjective]
      congr 1 <;> ext <;> simp [Fin.forall_fin_succ]
  let e := Fintype.equivFin ι
  rw [← e.symm.sum_comp, ← this, ← share_comap (LinearEquiv.funCongrLeft (𝒪 E)ᵐᵒᵖ M e).surjective]
  congr 1 <;> ext <;> simp [e.forall_congr_left]

theorem mulϖ_pi (s : ℝ) : mulϖ s (⊤ : Submodule (𝒪 E)ᵐᵒᵖ (ι → 𝒪 E)) = .pi .univ fun _ => mulϖ s ⊤ := by ext; simp

theorem exists_lat_scalar [DecidableEq ι] (a : Matrix ι κ E) :
    ∃ (S : Matrix ι ι E) (c : E), Retract S S ∧ Like a c ∧ lat (S * a) = lat (diagonal fun _ => c) := by
  obtain ⟨d, e⟩ := exists_eq_lat (fg_lat a)
  obtain ⟨S, c, r, h⟩ := exists_conj_scalar d
  have : lat (S * a) = lat (diagonal fun _ => c) := by
    rw [lat_mul, e, ← lat_mul, ← h]
    exact le_antisymm (lat_le_lat.2 ⟨S, r.left, by rw [mul_assoc _ S, r.eq, mul_one]⟩) (lat_le_lat.2 ⟨S, r.left, rfl⟩)
  exact ⟨S, c, r, ⟨fun s => by simpa [(within_of_mul_eq_one (s := 0) (s' := 0) r.eq r.left (by simpa using r.left)).rks_mul_left] using rks_eq_of_lat this s⟩, this⟩

theorem exists_img_pi (a : Matrix ι κ (𝒪 E)) : ∃ (u : Module.End (𝒪 E)ᵐᵒᵖ (ι → 𝒪 E)) (c : 𝒪 E), Injective u ∧ Submodule.map u ⊤ = ⊤ ∧
    Like (val a) c ∧ (Mx.img a).map u = .pi .univ fun _ => img c := by
  classical
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
  · exact ⟨1, 1, injective_id, Subsingleton.elim .., ⟨by simp [Subsingleton.elim a 0]⟩, Subsingleton.elim ..⟩
  obtain ⟨S, c, ⟨r, p, -⟩, l, e⟩ := exists_lat_scalar (val a)
  obtain ⟨y, q, k⟩ := lat_le_lat.1 e.ge
  lift c to 𝒪 E using le_v_diagonal.1 (k ▸ v_mid p q (v_val a)) i
  lift S to Matrix ι ι (𝒪 E) using p
  have r : S * S = 1 := val_inj.1 (by rwa [val_mul, val_one])
  have i : Involutive (lin S) := fun x => by simp [r]
  refine ⟨lin S, c, i.injective, by simp [LinearMap.range_eq_top, i.surjective], l, ?_⟩
  rw [← img_mul, ← img_diagonal]
  rw [← val_mul, show (diagonal fun _ : ι => (c : E)) = val (diagonal fun _ => c) from (diagonal_map (map_zero (𝒪.incl E))).symm] at e
  exact le_antisymm (lat_val_le.1 e.le) (lat_val_le.1 e.ge)

end MatrixLaw

section
variable (a : Matrix ι κ (𝒪 E))

@[simp] theorem rk_val : rk (val a) = rk a := rk_map (φ := 𝒪.incl E) (fun _ => rfl) a

theorem Len_top_img : Len ⊤ (Mx.img a) = Mx.len (val a) := by
  obtain ⟨u, c, i, t, l, e⟩ := exists_img_pi a
  rw [← Len.map_eq i, t, e, ← Submodule.pi_top .univ, Len.pi]; simp [l.len]

theorem Len_img_mulϖ (s : ℝ) : Len (Mx.img a) (mulϖ s ⊤) = Mx.poleAt s (val a) := by
  obtain ⟨u, c, i, t, l, e⟩ := exists_img_pi a
  rw [← Len.map_eq i, map_mulϖ, t, e, mulϖ_pi]; simp [l.poleAt, QuaternionForms.Len_img_mulϖ]

end

variable {a : Matrix ι κ E} {b : Matrix κ μ E}

end QuaternionForms.Mx
