import GaussianModel.MaassForms.Descent.Coordinates
import GaussianModel.MaassForms.Curve.ChineseRemainder

noncomputable section
namespace Maass.Descent.Separation
open GaussianFoundations GaussianFoundations.Galois Filter Topology Function MulAction

variable {Ω F : Lin} [Tensor Ω] [Tensor F] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P]
  {C : Curve Ω G P} {ι κ : Type} [Finite ι] {v : C.Var} {σ : PartialFieldEmb v.const F} {A : Ω.Sub ι} {T : Frame Ω G P} {g : G} {x y : P}

theorem eq_of_kernels (p : 0 < T.width) (h : ∀ ψ : Profile G, T.K (ψ.about x) = T.K (ψ.about y)) : x = y := by
  have k {V : Set G} (n : V ∈ 𝓝 1) : ∃ u ∈ V, u • x = y := by
    obtain ⟨W, n, l⟩ := exists_nhds_split_inv n
    obtain ⟨α, a, c, b⟩ := (thin_mass_pos.and ((thin_support (inv_mem_nhds_one G n)).and
      (tendsto_mass_thin.eventually_le_const (half_pos p)))).exists
    have : ¬Disjoint (α.about x) (α.about y) := fun d => by
      have := congrArg rk (T.K_add d)
      rw [h, inf_idem, T.rk_K_of_le (by simp; linarith), T.rk_K_of_le (by simp; linarith), mul_right_inj' T.unit_pos.ne'] at this
      simp only [Divisor.mass_add, Divisor.mass_about] at this; linarith
    obtain ⟨z, i, j⟩ : ∃ z, 0 < α.about x z ∧ 0 < α.about y z := by simpa [Divisor.disjoint_def, Divisor.apply_pos] using this
    obtain ⟨u, i', rfl⟩ := Divisor.about_pos.1 i
    obtain ⟨w, j, e⟩ := Divisor.about_pos.1 j
    exact ⟨_, l _ (c (subset_tsupport α j.ne')) _ (c (subset_tsupport α i'.ne')), by simp [mul_smul, ← e]⟩
  obtain ⟨V, n, i⟩ := exists_injOn_smul G P
  obtain ⟨u, m, rfl⟩ := k n
  by_contra z
  obtain ⟨w, m', e⟩ := k (inter_mem n (compl_singleton_mem_nhds (x := u) (by rintro rfl; simp at z)))
  exact m'.2 (i x m'.1 m e)

variable (v σ) in
structure Pt where
  val : PPoint v.field F
  const : val.Extends σ
  normal {ι : Type} [Finite ι] {A : Ω.Sub ι} : ¬v.field A → val A = ⊥

namespace Pt
variable {p q : Pt v σ}

theorem eq_iff : p = q ↔ ∀ (ι : Type) [Finite ι] (A : Ω.Sub ι), v.field A → p.val A = q.val A := by
  refine ⟨by rintro rfl; simp, fun h => ?_⟩
  obtain ⟨⟨⟨p, _, _⟩, _⟩, _, a⟩ := p
  obtain ⟨⟨⟨q, _, _⟩, _⟩, _, b⟩ := q
  obtain rfl : @p = @q := by funext ι _ A; exact (em _).elim (h ι A) fun n => (a n).trans (b n).symm
  rfl

open Classical in
def of (p : PPoint v.field F) (e : p.Extends σ) : Pt v σ where
  val := ⟨⟨fun A => if v.field A then p A else ⊥, fun a => by simpa [a] using p.rk_eq a, fun a b l => by simpa [a, b] using p.le_comap a b l⟩,
    fun g _ a => by simpa [a, v.field.perm_mem g a] using p.map_perm g a⟩
  const := ⟨e.le, fun a => (ite_eq_left (e.le a)).trans (e.eq a)⟩
  normal := (ite_eq_right ·)

theorem of_apply {p : PPoint v.field F} {e : p.Extends σ} (a : v.field A) : (of p e).val A = p A := ite_eq_left a

def K (p : Pt v σ) (T : Frame Ω G P) (ψ : Profile G) : F.Sub Unit := p.val (T.K (ψ.about v.pt))

variable [Complete Ω] [IsRich Ω]

instance instSMulCarrier : SMul G (Pt v σ) := ⟨fun g p => of (p.val.comp (v.tr g).toPPoint fun _ _ _ => v.field_tr g)
  ⟨v.const_le, fun a => (congrArg (p.val ·) (v.val_const (g • v.pt) a)).trans (p.const.eq a)⟩⟩

theorem smul_apply (a : v.field A) : (g • p).val A = p.val (v.tr g A) := of_apply a

instance instMulActionCarrier : MulAction G (Pt v σ) where
  one_smul p := eq_iff.2 fun _ _ A a => by rw [smul_apply a, v.tr_one a]
  mul_smul g h p := eq_iff.2 fun _ _ A a => by rw [smul_apply a, smul_apply a, smul_apply (v.field_tr g a), v.tr_tr g h a]

end Pt
end Maass.Descent.Separation
