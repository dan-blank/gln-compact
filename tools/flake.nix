{
  description = "Tools that take unused and repeated declarations out of a Lean project";
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/1e69be93f90631933f1b6cb823bc985c152d2575";
  outputs = { self, nixpkgs }: let
    pkgs = nixpkgs.legacyPackages.x86_64-linux;
    # The release of Lean as published, by its SHA-256; only the path of the loader is changed, so that it also runs without /lib64.
    lean = pkgs.stdenvNoCC.mkDerivation rec {
      pname = "lean"; version = "4.34.1";
      src = pkgs.fetchurl {
        url = "https://github.com/leanprover/lean4/releases/download/v${version}/lean-${version}-linux.tar.zst";
        sha256 = "47bf4bbd78f70c2e9670598ab7124d92b6efb7330ff33e5fbb4030f6fd72e4e4";
      };
      nativeBuildInputs = [ pkgs.zstd pkgs.patchelf ];
      dontConfigure = true; dontBuild = true; dontFixup = true;
      installPhase = ''
        mkdir -p $out; cp -r ./* $out/
        for f in $out/bin/*; do patchelf --set-interpreter ${pkgs.stdenv.cc.bintools.dynamicLinker} $f 2> /dev/null || true; done
      '';
    };
  in {
    packages.x86_64-linux.lean = lean;
    devShells.x86_64-linux.default = pkgs.mkShell {
      packages = [ lean ] ++ (with pkgs; [ cargo rustc python3 git bubblewrap util-linux zstd ]);
    };
  };
}
