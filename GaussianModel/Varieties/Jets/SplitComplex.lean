import GaussianModel.Varieties.Jets.TwoOutOfThree

noncomputable section
namespace GaussianVarieties.Jets
open Finset RamanujanBound Function DirectSum
open Fintype (card)

variable {A σ I Λ : Type} [Ring A] [Ring Λ] [BigLength Λ]

namespace Axial
variable [Fintype σ] [LinearOrder σ] {M : Type} [AddCommGroup M] [Module Λ M]

@[simps] def pi (P : Axial σ Λ M) (ι : Type) (a : ℤ) : Axial σ Λ (ι → M) where
  deg g := .pi .univ fun _ => P.deg (g + a)
  axis j := (P.axis j).compLeft ι
  axis_mem j g _ h i m := add_right_comm g a 1 ▸ P.axis_mem j (h i m)
  comm i j := LinearMap.ext fun v => funext fun l => LinearMap.congr_fun (P.comm i j) (v l)

omit [Fintype σ] [LinearOrder σ] in
theorem Finite.pi {P : Axial σ Λ M} (h : P.Finite) {ι : Type} [Fintype ι] {a} : (P.pi ι a).Finite := fun _ => mlen_pi_ne_top_of_forall fun _ => h _

theorem defect_pi {P : Axial σ Λ M} (h : P.Finite) {ι : Type} [Fintype ι] {a g} : (P.pi ι a).defect g ≤ card ι * P.defect (g + a) := by
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by simp) (defect_nonneg h)), ENNReal.ofReal_mul (by simp), ofReal_defect h, ofReal_defect h.pi,
    homOf_one, homOf_one, ENNReal.ofReal_natCast]
  let t : (Finset σ → ι → M) →ₗ[Λ] ι → Finset σ → M := ⟨⟨swap, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have e (c T i) : kos (P.pi ι a).axis c T i = kos P.axis (c · i) T := by simp [kos_apply]
  refine le_trans (le_trans (gap_le le_rfl ?_) ((gap_comap t _).trans_le (gap_le ?_ le_rfl)))
    ((gap_pi (A := fun _ : ι => P.chains (g + a) ⊓ (kos P.axis).ker) (B := fun _ => (P.chains (g + a)).map (kos P.axis))).trans (by simp [hom]))
  · intro c m
    choose b hb q using fun i => m i trivial
    exact ⟨swap b, fun T t i _ => add_right_comm g a _ ▸ hb i T t, funext₂ fun T i => (e ..).trans (congrFun (q i) T)⟩
  · rintro _ ⟨c, ⟨m, z⟩, rfl⟩ i t
    exact ⟨fun T u => (congrArg P.deg (add_right_comm g _ a)).le (m T u i t), funext fun T => (e ..).symm.trans (congrFun₂ z T i)⟩

variable (σ Λ) in
structure Step (c : ℕ) where
  (M N : ModuleCat.{0} Λ)
  P : Axial σ Λ M
  Q : Axial σ Λ N
  fin : P.Finite
  d : M →ₗ[Λ] N
  h : σ → N →ₗ[Λ] M
  hd : P.Hom Q 0 d
  hh (j) : Q.Hom P c (h j)
  eq (j m) : d (h j (d m)) = d ((P.axis j ^ c) m)

def Step.rel {c} (s : Step σ Λ c) : (σ → s.M) →ₗ[Λ] s.M := ∑ j, (s.P.axis j ^ c - s.h j ∘ₗ s.d) ∘ₗ .proj j

theorem Step.rel_single {c} (s : Step σ Λ c) (j m) : s.rel (Pi.single j m) = (s.P.axis j ^ c) m - s.h j (s.d m) := by
  rw [rel, LinearMap.sum_apply, Fintype.sum_eq_single j] <;> simp +contextual

omit [LinearOrder σ] in
theorem Step.d_rel {c} (s : Step σ Λ c) (m) : s.d (s.rel m) = 0 := by simp [rel, s.eq]

def Step.next {c} (s : Step σ Λ c) : Step σ Λ c where
  M := .of Λ (σ → s.M)
  N := s.M
  P := s.P.pi σ (-c)
  Q := s.P
  fin := s.fin.pi
  d := s.rel
  h j := .single Λ (fun _ => s.M) j
  hd := ⟨fun {g v} h => by
    rw [rel, LinearMap.sum_apply]
    exact sum_mem fun j _ => sub_mem (s.P.pow_mem j c (h j trivial) (by ring)) (by simpa using (s.hh j).mem (s.hd.mem (h j trivial))), fun j m => by
    have e (i m) : (s.P.axis i ^ c) (s.P.axis j m) = s.P.axis j ((s.P.axis i ^ c) m) := LinearMap.congr_fun ((s.P.comm i j).pow_left c) m
    simp [rel, e, s.hd.comm, (s.hh _).comm]⟩
  hh j := ⟨fun h i _ => by by_cases e : i = j <;> simp [e, h], fun _ _ => funext fun i => by by_cases e : i = j <;> simp [e]⟩
  eq j m := by
    have e (i m) : (s.P.axis i ^ c) ((s.P.axis j ^ c) m) = (s.P.axis j ^ c) ((s.P.axis i ^ c) m) := LinearMap.congr_fun ((s.P.comm i j).pow_pow c c) m
    have p (n : ℕ) : ((s.P.axis j).compLeft σ ^ n) m = fun i => (s.P.axis j ^ n) (m i) := by induction n <;> simp [pow_succ', *]; rfl
    refine (s.rel_single ..).trans ?_
    rw [s.d_rel]
    simp [rel, p, e, s.hd.pow, (s.hh _).pow]

theorem exact_le {L N : Type} [AddCommGroup L] [Module Λ L] [AddCommGroup N] [Module Λ N] {P₂ : Axial σ Λ L} {P₁ : Axial σ Λ M} {P₀ : Axial σ Λ N}
    (f₂ : P₂.Finite) (f₁ : P₁.Finite) (f₀ : P₀.Finite) {f g} (hf : P₂.Hom P₁ 0 f) (hg : P₁.Hom P₀ 0 g) (z : ∀ m, g (f m) = 0) {c : ℕ} {ε : ℝ}
    (split : ∀ j, ∃ h h', P₀.Hom P₁ c h ∧ P₁.Hom P₂ c h' ∧ ∀ m, h (g m) + f (h' m) = (P₁.axis j ^ c) m)
    (small : ∀ q : ℤ, |q| ≤ card σ * c → P₂.defect q ≤ ε ∧ P₁.defect q ≤ ε) :
    rlen Λ (P₁.deg 0) ≤ rlen Λ ((P₁.deg 0).map g) + rlen Λ ((P₂.deg 0).map f) + loss σ c * ε := by
  choose h h' hh hh' split using split
  let s (p : ℕ) : Step σ Λ c := p.rec ⟨.of Λ L, .of Λ M, P₂, P₁, f₂, f, h', hf, hh', fun j m => by simpa [z, hf.pow] using split j (f m)⟩ fun _ => .next
  let T (p : ℕ) : Σ V : ModuleCat.{0} Λ, Axial σ Λ V := p.casesOn ⟨.of Λ N, P₀⟩ fun p => ⟨(s p).N, (s p).Q⟩
  have pos : 0 ≤ ε := (defect_nonneg f₂).trans (small 0 (by simp; positivity)).1
  have le (p : ℕ) (q) : (s p).P.defect q ≤ (card σ + 1) ^ p * P₂.defect (q - p * c) := by
    induction p generalizing q with
    | zero => simp [s]
    | succ p ih =>
      refine (defect_pi (s p).fin).trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul (by simp) ((ih _).trans_eq (by congr 2; push_cast; ring)) (defect_nonneg (s p).fin) (by positivity)
  refine homology_le' (M := fun p => (T p).1) (fun p => (T p).2) (fun | 0 => f₀ | 1 => f₁ | p + 2 => (s p).fin) (fun | 0 => g | p + 1 => (s p).d)
    (fun | 0 => hg | p + 1 => (s p).hd) (fun | 0 => z | p + 1 => (s p).d_rel)
    (fun j => ⟨fun | 0 => h j | p + 1 => (s p).h j, fun | 0 => hh j | p + 1 => (s p).hh j,
      fun | 0, _ => split j | p + 1, _ => fun m => add_eq_of_eq_sub' ((s p).rel_single j m)⟩) fun p l q k => ?_
  obtain _ | p := p
  · exact (small _ (by simp; exact_mod_cast k)).2.trans (le_mul_of_one_le_left pos (one_le_pow₀ (by simp)))
  · refine (le p _).trans (mul_le_mul (pow_le_pow_right₀ (by simp) (by omega)) (small _ ?_).1 (defect_nonneg f₂) (by positivity))
    zify at k l
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

end Axial

namespace AdditiveFunctorModule
variable {s : I → Scale A σ} {P : Set (I → Idx)} (M : AdditiveFunctorModule s P Λ) {U V W : P} {a b c : ℤ}

abbrev Total (V : P) := ⨁ a, M.obj V a

def incl (V : P) (a : ℤ) : M.obj V a →ₗ[Λ] M.Total V := lof Λ ℤ (M.obj V ·) a

def total (V W : P) (e : ℤ) (f : ∀ i, Matrix (V.1 i) (W.1 i) A) : M.Total V →ₗ[Λ] M.Total W :=
  toModule Λ ℤ _ fun a => M.incl W (a + e) ∘ₗ M.map V W a _ f

theorem total_incl {e} (h : a + e = b) (f m) : M.total V W e f (M.incl V a m) = M.incl W b (M.map V W a b f m) := by
  subst h; exact toModule_lof ..

@[elab_as_elim] theorem total_induction {C : M.Total V → Prop} (incl : ∀ a m, C (M.incl V a m)) (add : ∀ m n, C m → C n → C (m + n)) (m) : C m :=
  DirectSum.induction_on m (by simpa using incl 0 0) incl add

theorem total_mul {f : ∀ i, Matrix (U.1 i) (V.1 i) A} {g : ∀ i, Matrix (V.1 i) (W.1 i) A} (hf : ∀ i, (s i).Maps 0 a (f i)) (hg : ∀ i, (s i).Maps 0 b (g i)) (e : a + b = c) (m) :
    M.total V W b g (M.total U V a f m) = M.total U W c (fun i => f i * g i) m := by
  refine M.total_induction (fun d m => ?_) (by simp +contextual) m
  rw [M.total_incl rfl, M.total_incl rfl, M.total_incl (b := d + a + b) (by omega), ← M.map_mul (b := d + a) (fun i => (hf i).cast) fun i => (hg i).cast]; rfl

theorem map_zero : M.map V W a b (fun _ => 0) = 0 := by
  simpa using M.map_add (V := V) (W := W) (a := a) (b := b) (fun _ => Scale.maps_zero) fun _ => Scale.maps_zero

theorem total_comm {f : ∀ i, Matrix (V.1 i) (W.1 i) A} (hf : ∀ i, (s i).Maps 0 a (f i)) (j m) :
    M.total V W a f (M.total V V 1 (fun i => (s i).pow _ j 1) m) = M.total W W 1 (fun i => (s i).pow _ j 1) (M.total V W a f m) := by
  rw [M.total_mul (a := 1) (fun i => (s i).maps_pow j (c := 1) rfl) hf (add_comm ..), M.total_mul (b := 1) hf (fun i => (s i).maps_pow j (c := 1) rfl) rfl]
  simp only [Scale.pow_comm]

def axial (V : P) (a : ℤ) : Axial σ Λ (M.Total V) where
  deg g := (M.incl V (a + g)).range
  axis j := M.total V V 1 fun i => (s i).pow _ j 1
  axis_mem _ _ _ := fun ⟨_, e⟩ => ⟨_, e ▸ (M.total_incl (add_assoc ..) ..).symm⟩
  comm i j := LinearMap.ext fun m => M.total_comm (a := 1) (f := fun l => (s l).pow _ i 1) (fun l => (s l).maps_pow i rfl) j m

variable [Fintype σ] [LinearOrder σ]

variable {tw : ℕ → ℤ} {L : ∀ i, Cx (s i) tw} (hP : ∀ p, (fun i => (L i).V p) ∈ P) {c p : ℕ} {g : ℤ} {ε : ℝ}

end AdditiveFunctorModule
end GaussianVarieties.Jets
