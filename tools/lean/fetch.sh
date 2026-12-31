#!/usr/bin/env bash
# fetch.sh LEAN4 DEPS: what build.sh needs besides the release of Lean and the sources: compiler and headers, the ones the release
# was built with. LEAN4: a clone of https://github.com/leanprover/lean4. DEPS: new. Needs network, curl, tar, zstd, nix (flakes).
set -euo pipefail
L=$(realpath "$1"); [ ! -e "$2" ] || { echo "$2 is there already" >&2; exit 1; }
mkdir -p "$2"/{dl,llvm,mi,libuv,glibc,gmp,openssl}; D=$(realpath "$2"); cd "$D/dl"
get() { curl -fsSL --proto '=https' -o "$1" "$2"; echo "$3  $1" | sha256sum -c --quiet; }
get llvm.tar.zst https://github.com/leanprover/lean-llvm/releases/download/22.1.4/lean-llvm-x86_64-linux-gnu.tar.zst e6fd0de8f5dfe0845ca92ce93f3dbe2a8b45eb14565c0646da4b671f1572ff6c
get mi.tar.gz https://github.com/microsoft/mimalloc/archive/refs/tags/v3.4.4.tar.gz 8ba991a7266983bd5eefc36e140c24734f720fd9b1fd79ddaeff44ea85d16760
get uv.tar.gz https://github.com/libuv/libuv/archive/refs/tags/v1.48.0.tar.gz 8c253adb0f800926a6cbd1c6576abae0bc8eb86a4f891049b72f9e5b7dc58f33
for p in llvm:llvm.tar.zst mi:mi.tar.gz libuv:uv.tar.gz; do tar -xf "${p#*:}" -C "$D/${p%:*}" --strip-components=1; done
# headers of glibc 2.26, GMP and OpenSSL: from the inputs that Lean's own flake.lock pins
git -C "$L" show v4.34.1:flake.nix > flake.nix; git -C "$L" show v4.34.1:flake.lock > flake.lock
mkdir f; mv flake.nix flake.lock f/
# outputSpecified: without it nix gives the programs of an old glibc, not its headers
dev() { nix build --impure --no-link --print-out-paths --expr "(import (builtins.getFlake \"path:$D/dl/f\").inputs.$1 { system = \"x86_64-linux\"; }).$2.dev // { outputSpecified = true; }"; }
glibc=$(dev nixpkgs-older glibc); gmp=$(dev nixpkgs gmp); ssl=$(dev nixpkgs openssl)
ln -s "$glibc/include" "$D/glibc/include"; ln -s "$gmp/include/gmp.h" "$D/gmp/gmp.h"; ln -s "$ssl/include" "$D/openssl/include"
for h in glibc/include/stdio.h gmp/gmp.h openssl/include/openssl/ssl.h mi/src/static.c llvm/bin/clang++; do [ -e "$D/$h" ] || { echo "missing: $D/$h" >&2; exit 1; }; done
echo "done: $D"
