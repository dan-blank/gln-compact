import ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.ArtinConductor
import Functoriality.Statements.Assembly.LocalGlobal.Conductors
import Functoriality.Statements.Assembly.LocalGlobal.Part01
import ArtinConjecture.GaloisFields.Assembly.CyclicBaseChange.Prerequisites
noncomputable section
namespace ArtinSoluble.X.ConductorStepBounds.Cond
open Filter Topology LocalCorrespondence
open ArtinGalois.AutomorphicAnalyticInputs (weilDeligneArtinConductor)

def far : Filter ℂ := comap Complex.re atTop ⊓ codiscrete ℂ

instance : far.NeBot := (atTop_basis_Ioi.comap Complex.re).inf_neBot_iff.2 fun r _ s h =>
  (𝓝[≠] (r + 1 : ℂ)).nonempty_of_mem (inter_mem (nhdsWithin_le_nhds ((isOpen_Ioi.preimage Complex.continuous_re).mem_nhds (by simp)))
    (by simpa using disjoint_principal_right.1 (mem_codiscrete.1 h _)))

def About (q : ℕ) (f : ℂ → ℂ) (a C : ℝ) : Prop :=
  ∃ m : ℝ, |m - a| ≤ C ∧ ∃ c ≠ 0, Tendsto (fun s => f s * Complex.exp ((m * Real.log q : ℝ) * s)) far (𝓝 c)

variable {q n : ℕ} {f g : ℂ → ℂ} {a b C D : ℝ} {c : ℂ}

theorem decay (h : a < 0) : Tendsto (fun s => Complex.exp (a * s)) far (𝓝 0) := Complex.tendsto_exp_nhds_zero_iff.2 <| by
  simp only [Complex.re_ofReal_mul]
  exact (tendsto_comap.mono_left inf_le_left).const_mul_atTop_of_neg h

theorem rate_le {d} (h : Tendsto (fun s => f s * Complex.exp (a * s)) far (𝓝 d)) (k : Tendsto (fun s => f s * Complex.exp (b * s)) far (𝓝 c)) (c0 : c ≠ 0) : a ≤ b :=
  le_of_not_gt fun l => c0 (tendsto_nhds_unique k (by simpa [mul_assoc, ← Complex.exp_add, sub_mul] using h.mul (decay (sub_neg.2 l))))

namespace About

theorem mul : About q f a C → About q g b D → About q (fun s => f s * g s) (a + b) (C + D) := fun ⟨m, l, c, c0, h⟩ ⟨m', l', d, d0, k⟩ =>
  ⟨m + m', by grind, _, mul_ne_zero c0 d0, (h.mul k).congr fun s => by simp only [add_mul, Complex.ofReal_add, Complex.exp_add]; ring⟩

theorem const (c0 : c ≠ 0) : About q (fun _ => c) 0 0 := ⟨0, by simp, c, c0, by simp⟩

theorem mono (h : About q f a C) (e : ∀ s, f s = g s) (l : C + |a - b| ≤ D) : About q g b D := funext e ▸ h.imp fun m => And.imp_left (by grind)

theorem congr (h : About q f a C) (c0 : c ≠ 0) (e : BaseChangeAndInduction.MeromorphicEq g fun s => c * f s) : About q g a C := by
  obtain ⟨m, l, d, d0, h⟩ := (const c0).mul h
  exact ⟨m, by simpa using l, d, d0, h.congr' ((EventuallyEq.filter_mono e inf_le_right).symm.mul .rfl)⟩

theorem unique (q1 : 1 < q) : About (q ^ n) f a C → About q f b D → |n * a - b| ≤ n * C + D := fun ⟨m, l, c, c0, h⟩ ⟨m', l', d, d0, k⟩ => by
  have e := (rate_le h k d0).antisymm (rate_le k h c0)
  rw [Nat.cast_pow, Real.log_pow, ← mul_assoc] at e
  obtain rfl := mul_right_cancel₀ (Real.log_pos (Nat.one_lt_cast.2 q1)).ne' e
  rw [abs_le] at *
  constructor <;> nlinarith [n.cast_nonneg (α := ℝ)]

end About

theorem aw : ArtinGalois.BaseChangeLemmaOfInputs.IsArtinConductorExponent := A12.artinConductor_identification (WeilDeligneDictionary.conductorsS LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) (local_langlands_of_supercuspidal_correspondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal)

variable {ar ε r} (L : IsLocalLanglandsData ar ε r) {x : LF} (M : LocalFieldModel x)
include L

end ArtinSoluble.X.ConductorStepBounds.Cond
