{ pkgs, src }:
let
  inherit (import ./checker.nix { inherit pkgs; }) checker image;
  exporter = pkgs.fetchFromGitHub {
    owner = "leanprover";
    repo = "lean4export";
    rev = "c9f8373f8a37a65c0ed9bfd20480a3d7481a163e";
    hash = "sha256-wtFjSNEE4MhLZ638X1SaaT33RNljsLXUvhA/XpvanSw=";
  };

  paper = name: rev: hash:
    let
      upstream = pkgs.fetchFromGitHub {
        owner = "Aqissiaq";
        repo = "ICTAC-DenotSymbEx";
        inherit rev hash;
      };
      input = pkgs.runCommand "${name}-export" {
        nativeBuildInputs = [ pkgs.lean ];
      } ''
        set -euo pipefail
        export HOME="$TMPDIR" LEAN_NUM_THREADS="$NIX_BUILD_CORES" LC_ALL=C
        cp -r --no-preserve=mode ${src} source
        cd source
        root=$PWD
        lean --version | tee version
        grep -Fq 'version 4.36.0,' version
        lake build ${name}
        export LEAN_PATH="$root/.lake/build/lib/lean:$PWD"
        cp ${exporter}/{Main,Export}.lean .
        lean -o Export.olean Export.lean
        readarray -t declarations < checks/${name}/export
        mkdir -p "$out/upstream"
        lean --run Main.lean ${name} -- "''${declarations[@]}" > "$out/Lean4.out"
        cp ${upstream}/*.v "$out/upstream/"
        cp version checks/${name}/{*.v,export,compile.sh} checks/verify.sh "$out/"
        cd "$out"
        # Importer 0.0.1 registers these primitives under their Lean 3 names.
        sed -e 's/ #NS 0 Quot$/ #NS 0 quot/' -e 's/ #NS 0 Eq$/ #NS 0 eq/' Lean4.out > Port.out
        test -s Port.out
        source "$root/checks/${name}/inventory.sh"
        sha256sum Lean4.out Port.out > SHA256SUMS
      '';
    in {
      check = pkgs.runCommand "${name}-comparison" {
        nativeBuildInputs = [ checker ];
      } ''
        mkdir "$out"
        cp -r ${input}/. "$out/"
        bash ${input}/verify.sh ${input} > "$out/rocq.log" 2>&1 || {
          tail -60 "$out/rocq.log" >&2
          exit 1
        }
        tail -1 "$out/rocq.log"
      '';

      docker = pkgs.writeShellScriptBin "check-${pkgs.lib.toLower name}" ''
        export PATH="${pkgs.lib.makeBinPath [ pkgs.coreutils ]}:$PATH"
        input=${input}
        archive=${image}
        tag=${image.imageName}:${image.imageTag}
        ${builtins.readFile ./docker.sh}
      '';
    };

  ictac = paper "ICTAC" "4d2136d9920bfe9f0a1a11bb9dd15b3efbb05136"
    "sha256-n95DG1qa20DgmBN/pqPhrO81vSClOyzccP7znYMz9e8=";
  tcs = paper "TCS" "dc73cccea813a53b40717a48d5f77c72298d87e2"
    "sha256-RTAD5Fmao15+g77kND+tup62STQBaDEH3K2H2pFjRmM=";
in {
  packages = {
    checker-image = image;
    check-ictac = ictac.docker;
    check-tcs = tcs.docker;
  };
  checks = {
    ictac = ictac.check;
    tcs = tcs.check;
    comparison = pkgs.runCommand "Comparison-check" { nativeBuildInputs = [ pkgs.lean ]; } ''
      export HOME="$TMPDIR"
      cp -r --no-preserve=mode ${src} source
      cd source
      lake build Comparison
      lake env lean checks/Comparison.lean > "$out"
      cat "$out"
    '';
    fac2021 = pkgs.runCommand "FAC2021-check" { nativeBuildInputs = [ pkgs.lean ]; } ''
      export HOME="$TMPDIR"
      cp -r --no-preserve=mode ${src} source
      cd source
      lake build FAC2021
      lake env lean checks/FAC2021.lean > "$out"
      cat "$out"
    '';
    ifm = pkgs.runCommand "IFM-check" { nativeBuildInputs = [ pkgs.lean ]; } ''
      export HOME="$TMPDIR"
      cp -r --no-preserve=mode ${src} source
      cd source
      lake build IFM TCS.Maps
      lake env lean checks/IFM.lean > "$out"
      cat "$out"
    '';
    king = pkgs.runCommand "King1976-check" { nativeBuildInputs = [ pkgs.lean ]; } ''
      export HOME="$TMPDIR"
      cp -r --no-preserve=mode ${src} source
      cd source
      lake build King1976
      lake env lean checks/King.lean > "$out"
      cat "$out"
    '';
  };
}
