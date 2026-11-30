// Exact F(r,s,t) for 2-increasing sequences in [r]x[s]x[t] via frontier dynamic programming.
// Chain j = {x0 = j}. Appending p (coords 1,2) to chain j is legal iff p >> last_i (i >= j)
// and p !<= last_i (i < j). Legality is monotone in the state, so branch on minimal p only.
// Usage: chain_dp r s t [r s t ...]   (r*bits(s,t) <= 128)
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <chrono>
#include <string>
using u128 = unsigned __int128;

static int R, S, T, B;
static std::vector<u128> keys;
static std::vector<uint8_t> vals;  // 0 = empty slot, else g+1
static size_t mask, used;

static inline int px(u128 st, int i) { int c = (int)((st >> (i * B)) & ((1u << B) - 1)); return c / (T + 1); }
static inline int py(u128 st, int i) { int c = (int)((st >> (i * B)) & ((1u << B) - 1)); return c % (T + 1); }
static inline u128 setp(u128 st, int i, int x, int y) {
  u128 m = (u128)((1u << B) - 1) << (i * B);
  return (st & ~m) | ((u128)(x * (T + 1) + y) << (i * B));
}
static inline size_t hsh(u128 k) {
  uint64_t a = (uint64_t)k, b = (uint64_t)(k >> 64);
  uint64_t h = a * 0x9E3779B97F4A7C15ULL ^ (b + 0x7F4A7C15ULL) * 0xC2B2AE3D27D4EB4FULL;
  return (size_t)(h ^ (h >> 29));
}
static void grow();
static uint8_t* slot(u128 k, bool& found) {
  size_t i = hsh(k) & mask;
  while (vals[i]) { if (keys[i] == k) { found = true; return &vals[i]; } i = (i + 1) & mask; }
  found = false; return &vals[i];
}
static void grow() {
  std::vector<u128> ok = std::move(keys); std::vector<uint8_t> ov = std::move(vals);
  size_t n = (mask + 1) * 2; keys.assign(n, 0); vals.assign(n, 0); mask = n - 1;
  for (size_t i = 0; i < ov.size(); i++) if (ov[i]) { bool f; uint8_t* p = slot(ok[i], f); keys[p - &vals[0]] = ok[i]; *p = ov[i]; }
}

// Minimal legal points for appending to chain j.
static int corners(u128 st, int j, int* ox, int* oy) {
  int mx = 0, my = 0;
  for (int i = j; i < R; i++) { if (px(st, i) > mx) mx = px(st, i); if (py(st, i) > my) my = py(st, i); }
  mx++; my++;
  int n = 0, best = T + 1;
  for (int x = mx; x <= S; x++) {
    int y = my;
    for (int i = 0; i < j; i++) { int qx = px(st, i), qy = py(st, i); if (qx >= x && qy + 1 > y) y = qy + 1; }
    if (y < best && y <= T) { ox[n] = x; oy[n] = y; n++; best = y; }
  }
  return n;
}

static int g(u128 st) {
  bool f; uint8_t* p = slot(st, f);
  if (f) return *p - 1;
  int best = 0, cx[256], cy[256];
  for (int j = 0; j < R; j++) {
    int n = corners(st, j, cx, cy);
    for (int k = 0; k < n; k++) { int v = 1 + g(setp(st, j, cx[k], cy[k])); if (v > best) best = v; }
  }
  if (2 * (used + 1) > mask) grow();
  p = slot(st, f); keys[p - &vals[0]] = st; *p = (uint8_t)(best + 1); used++;
  return best;
}

static bool lt2(const int* a, const int* b) { return (a[0] < b[0]) + (a[1] < b[1]) + (a[2] < b[2]) >= 2; }

int main(int argc, char** argv) {
  // "sweep r smax tmax rstmax": all boxes r <= s <= smax, s <= t <= tmax, r*s*t <= rstmax.
  std::vector<int> boxes;
  if (argc == 6 && std::string(argv[1]) == "sweep") {
    int r = atoi(argv[2]), smax = atoi(argv[3]), tmax = atoi(argv[4]); long cap = atol(argv[5]);
    for (int s = r; s <= smax; s++) for (int t = s; t <= tmax; t++) if ((long)r * s * t <= cap) boxes.insert(boxes.end(), {r, s, t});
  } else for (int a = 1; a < argc; a++) boxes.push_back(atoi(argv[a]));
  for (size_t a = 0; a + 2 < boxes.size(); a += 3) {
    R = boxes[a]; S = boxes[a + 1]; T = boxes[a + 2];
    B = 1; while ((1 << B) < (S + 1) * (T + 1)) B++;
    if (R * B > 128) { printf("SKIP (%d,%d,%d) too wide\n", R, S, T); continue; }
    auto t0 = std::chrono::steady_clock::now();
    keys.assign(1 << 20, 0); vals.assign(1 << 20, 0); mask = (1 << 20) - 1; used = 0;
    u128 st = 0; int L = g(st);
    std::vector<std::vector<int>> seq;
    int cx[256], cy[256];
    for (int left = L; left > 0; left--) {
      bool done = false;
      for (int j = 0; j < R && !done; j++) {
        int n = corners(st, j, cx, cy);
        for (int k = 0; k < n && !done; k++) {
          u128 nx = setp(st, j, cx[k], cy[k]);
          if (1 + g(nx) == left) { seq.push_back({j + 1, cx[k], cy[k]}); st = nx; done = true; }
        }
      }
    }
    bool ok = (int)seq.size() == L;
    for (size_t i = 0; i < seq.size() && ok; i++) {
      if (seq[i][0] < 1 || seq[i][0] > R || seq[i][1] < 1 || seq[i][1] > S || seq[i][2] < 1 || seq[i][2] > T) ok = false;
      for (size_t k = i + 1; k < seq.size() && ok; k++) if (!lt2(seq[i].data(), seq[k].data())) ok = false;
    }
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    long rst = (long)R * S * T;
    printf("F(%d,%d,%d)=%d L^2=%d rst=%ld slack=%ld states=%zu replay=%s time=%.1fs%s\n", R, S, T, L, L * L, rst,
           rst - (long)L * L, used, ok ? "OK" : "FAIL", sec, (long)L * L > rst ? "  *** VIOLATION ***" : "");
    printf("WITNESS:");
    for (auto& e : seq) printf(" (%d,%d,%d)", e[0], e[1], e[2]);
    printf("\n");
    fflush(stdout);
  }
}
