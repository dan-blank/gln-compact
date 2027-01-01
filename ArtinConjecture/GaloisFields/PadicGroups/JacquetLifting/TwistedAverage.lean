import Mathlib
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f41
variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
def FixesVector (π : Representation ℂ G V) (H : Subgroup G) (v : V) : Prop := ∀ h ∈ H, π h v = v
variable {π : Representation ℂ G V} {K H L : Subgroup G} {v : V}

end ArtinGaloisProofs.f41
