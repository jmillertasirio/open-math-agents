// Families of independent marks stored by Histogram.cpp, in file order.
#pragma once
namespace histograms {
constexpr int pairs[][2] = {{1, 2},  {1, 3}, {1, 4}, {2, 3}, {2, 4}, {1, 6},  {2, 5},
                            {2, 6},  {1, 8}, {2, 7}, {3, 6}, {4, 5}, {2, 8},  {4, 6},
                            {1, 10}, {2, 9}, {3, 8}, {4, 7}, {5, 6}, {1, 12}, {2, 11},
                            {3, 10}, {4, 9}, {5, 8}, {6, 7}};
constexpr int triples[][3] = {{1, 2, 4}, {1, 2, 8}, {1, 4, 6}, {2, 3, 6}, {1, 4, 8}, {2, 4, 7}};
} // namespace histograms
