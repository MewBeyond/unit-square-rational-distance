"""Run each independent symbolic calculation once, serially and fail closed."""
from pathlib import Path
from subprocess import run
from sys import executable
from os import environ

HERE=Path(__file__).resolve().parent
CHECKS=("geometry","jets","ends","seven","many","curves","conics","orbits","higher","quintic",
        "biquadratic","plane_cubics","picard","complement","canonical",
        "degree_six","plane_quartics","third","quintic_grid","octics",
        "quintic_paired","quintic_single","examples")


if __name__=="__main__":
    if not __debug__ or environ.get("PYTHONOPTIMIZE"):
        raise SystemExit("Run without Python optimization")
    env=dict(environ, PYTHONUTF8="1", PYTHONHASHSEED="0", OPENBLAS_NUM_THREADS="1",
             OMP_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")
    for stem in CHECKS:
        print(f"--- {stem}.py ---", flush=True)
        run([executable, "-u", str(HERE/f"{stem}.py")], cwd=HERE.parent,
            check=True, env=env)
    print("All symbolic checks passed.")
