#!/usr/bin/env bash
# Fetch and verify the exact public dependency sources used by the proof.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .deps
tmp=$(mktemp -d .deps/prepare.XXXXXXXX)
trap 'rm -rf -- "$tmp"' EXIT
sparse_rev=4e9ba4e92903b9da9080b82d56e260a2eeecbe8e
hilbert_rev=45c42d03ac134216ecc9f448831e73edfd129331
if [[ ! -d .deps/sparse ]]; then
  curl -fsSL --retry 3 "https://codeload.github.com/h-lu/sparse-lienard-limit-cycles-public/tar.gz/$sparse_rev" -o "$tmp/sparse.tar.gz"
  printf '%s  %s\n' f1b2344f721bdfd21e389040e4f06840b63688adbb511c8ef0b2c8168b816f38 "$tmp/sparse.tar.gz" | sha256sum -c --quiet
  mkdir "$tmp/sparse"
  tar -xzf "$tmp/sparse.tar.gz" --strip-components=2 -C "$tmp/sparse" "sparse-lienard-limit-cycles-public-$sparse_rev/formalization"
  mv -T "$tmp/sparse" .deps/sparse
fi
(cd .deps/sparse; sha256sum --quiet -c ../../sparse-source.sha256; sha256sum --quiet -c vendor/SHA256SUMS)
if [[ ! -d .deps/sparse/.deps/hilbert16 ]]; then
  curl -fsSL --retry 3 "https://codeload.github.com/AscendFoam/hilbert16-power-lower-bound-lean/tar.gz/$hilbert_rev" -o "$tmp/hilbert16.tar.gz"
  printf '%s  %s\n' e9e37086e345274ef5fc49d018b26a4df3a40495a3437743d4d706b72c442e65 "$tmp/hilbert16.tar.gz" | sha256sum -c --quiet
  mkdir -p "$tmp/hilbert16" .deps/sparse/.deps
  tar -xzf "$tmp/hilbert16.tar.gz" --strip-components=1 -C "$tmp/hilbert16"
  patch -s -p1 --directory="$tmp/hilbert16" < .deps/sparse/vendor/lean-4.36.patch
  mv -T "$tmp/hilbert16" .deps/sparse/.deps/hilbert16
fi
(cd .deps/sparse
digest=$(find .deps/hilbert16/lean -name .lake -prune -o -type f \( -name '*.lean' -o -name lean-toolchain \) -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum)
[[ ${digest%% *} == e62129d95a18e809d936049f82b937659023c91a10a283f9ce2ba03b817abb74 ]]
)
