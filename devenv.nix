{
  config,
  lib,
  pkgs,
  ...
}:

let
  lakeDir = "${config.devenv.root}/.lake";
  arkheionVersion = "0.1.3";
  arkheion = pkgs.fetchzip {
    url = "https://packages.typst.org/preview/arkheion-${arkheionVersion}.tar.gz";
    stripRoot = false;
    hash = "sha256-S3m8mSSfTa75qog5ZE6EVjZxcIK73aOEgwsFyDsJoK4=";
  };
in
{
  packages = [
    pkgs.coreutils
    pkgs.gnugrep
    pkgs.elan
    pkgs.git
    pkgs.curl
    pkgs.python3
    pkgs.typst
  ]
  ++ lib.optional pkgs.stdenv.isLinux pkgs.bubblewrap;

  env = {
    ELAN_HOME = "${lakeDir}/elan";
    ELAN_TOOLCHAIN = lib.removeSuffix "\n" (builtins.readFile ./lean-toolchain);
    LAKE_CACHE_DIR = "${lakeDir}/cache";
    MATHLIB_CACHE_DIR = "${lakeDir}/mathlib-cache";
    TYPST_IGNORE_SYSTEM_FONTS = "true";
    TYPST_PACKAGE_PATH = pkgs.linkFarm "typst-packages" [
      {
        name = "preview/arkheion/${arkheionVersion}";
        path = arkheion;
      }
    ];
  };

  scripts.np5-cache.exec = ''
    set -euo pipefail
    cd "$DEVENV_ROOT"
    bash scripts/cache-mathlib.sh
  '';

  scripts.np5-build.exec = ''
    set -euo pipefail
    cd "$DEVENV_ROOT"
    lake build
    typst compile paper/main.typ
  '';

  scripts.np5-check.exec = ''
    set -euo pipefail
    cd "$DEVENV_ROOT"
    np5-build
    lake env lean scripts/check_problem_five.lean
    for check in fifth mixed octet paper; do
      python3 "scripts/check_$check.py"
    done
  '';
}
